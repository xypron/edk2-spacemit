/** @file
*
*  Copyright (c) 2025, Spacemit Limited. All rights reserved.
*  Copyright (c) 2024, Rivos, Inc.
*
*  SPDX-License-Identifier: BSD-2-Clause-Patent
*
**/

#include <libfdt.h>
#include <Library/DebugLib.h>
#include <Library/MemoryAllocationLib.h>
#include <Library/UefiBootServicesTableLib.h>
#include <Library/UefiLib.h>
#include <Library/HobLib.h>
#include <Library/PrintLib.h>
#include <Library/TimerLib.h>
#include <Uefi/UefiBaseType.h>

#include <Protocol/PlatformInfo.h>
#include <Protocol/GraphicsOutput.h>
#include <Library/BaseMemoryLib.h>
#include <Library/PcdLib.h>
#include <Protocol/EmbeddedGpio.h>
#include <K3/Library/K3PcieHostBridgeLib/K3PciePcdConfig.h>
#include "FdtFixupDxe.h"

#define SHIFT1  29
#define MASK1   0x5555555555555555ULL
#define SHIFT2  17
#define MASK2   0x71d67fffeda60000ULL
#define SHIFT3  37
#define MASK3   0xfff7eee000000000ULL
#define SHIFT4  43

//
// Handle for the fdt fixup Protocol
//
STATIC EFI_HANDLE              mHandle                = NULL;
STATIC PLATFORM_INFO_PROTOCOL  *mPlatformInfoProtocol = NULL;

STATIC
UINT64
Rand (
  VOID
  )
{
  UINT64  Y = GetPerformanceCounter ();

  Y ^= (Y >> SHIFT1) & MASK1;
  Y ^= (Y << SHIFT2) & MASK2;
  Y ^= (Y << SHIFT3) & MASK3;
  Y ^= Y >> SHIFT4;

  return Y;
}

STATIC
VOID
GenerateRandomEthaddr (
  UINT8  *MacAddr
  )
{
  INT32  I;

  MacAddr[0] = 0xfe;
  MacAddr[1] = 0xfe;
  MacAddr[2] = 0xfe;

  DEBUG ((DEBUG_INFO, "Build random mac address\n"));
  for (I = 3; I < 6; I++) {
    MacAddr[I] = (UINT8)Rand ();
  }
}

STATIC
VOID
IncreaseEthaddr (
  UINT8  *MacAddr,
  UINT8  *NewMacAddr,
  UINT8  Offset
  )
{
  CopyMem (NewMacAddr, MacAddr, 6);

  NewMacAddr[5] += Offset;
  if (NewMacAddr[5] < MacAddr[5]) {
    NewMacAddr[4]++;
    if (0 == NewMacAddr[4]) {
      NewMacAddr[3]++;
    }
  }
}

STATIC
INT32
FdtPackReg (
  CONST VOID  *Fdt,
  VOID        *Buf,
  UINT64      Address,
  UINT64      Size
  )
{
  INT32  AddressCells = fdt_address_cells (Fdt, 0);
  INT32  SizeCells    = fdt_size_cells (Fdt, 0);
  CHAR8  *P           = Buf;

  if (AddressCells == 2) {
    *(fdt64_t *)P = cpu_to_fdt64 (Address);
  } else {
    *(fdt32_t *)P = cpu_to_fdt32 (Address);
  }

  P += 4 * AddressCells;

  if (SizeCells == 2) {
    *(fdt64_t *)P = cpu_to_fdt64 (Size);
  } else {
    *(fdt32_t *)P = cpu_to_fdt32 (Size);
  }

  P += 4 * SizeCells;

  return P - (CHAR8 *)Buf;
}

STATIC
VOID
UpdateSerialNumber (
  IN VOID  *Fdt
  )
{
  CHAR8  Serial[64], *P = Serial;
  INT32  Ret;

  SetMem (Serial, sizeof (Serial), 0);
  if (EFI_ERROR (
        mPlatformInfoProtocol->GetPlatformInfo (
                                 mPlatformInfoProtocol,
                                 "serial#",
                                 Serial,
                                 sizeof (Serial)
                                 )
        ))
  {
    P = (CHAR8 *)PcdGetPtr (PcdDefaultSerialNumber);
  }

  Ret = fdt_setprop (Fdt, 0, "serial-number", P, AsciiStrLen (P) + 1);
  if (Ret < 0) {
    DEBUG ((DEBUG_WARN, "Set serial-number fail(%a).\n", fdt_strerror (Ret)));
  }
}

STATIC
VOID
UpdatePartNumber (
  IN VOID  *Fdt
  )
{
  CHAR8  Part[64], *P = Part;
  INT32  Ret;

  SetMem (Part, sizeof (Part), 0);
  if (EFI_ERROR (
        mPlatformInfoProtocol->GetPlatformInfo (
                                 mPlatformInfoProtocol,
                                 "part#",
                                 Part,
                                 sizeof (Part)
                                 )
        ))
  {
    P = (CHAR8 *)PcdGetPtr (PcdDefaultPartNumber);
  }

  Ret = fdt_setprop (Fdt, 0, "part-number", P, AsciiStrLen (P) + 1);
  if (Ret < 0) {
    DEBUG ((DEBUG_WARN, "Set part-number fail(%a).\n", fdt_strerror (Ret)));
  }
}

STATIC
VOID
UpdateMacAddr (
  IN VOID  *Fdt
  )
{
  INT32        I, N, Offset, NodeOff, AliasesOff;
  UINT8        Mac[6], MacTemp[6];
  CONST CHAR8  *Name, *Path, *Status;
  BOOLEAN      MacValid = FALSE;
  CHAR8        EtherPaths[8][128];
  INT32        PathCount = 0;

  if (!EFI_ERROR (
         mPlatformInfoProtocol->GetPlatformInfo (
                                  mPlatformInfoProtocol,
                                  "ethaddr",
                                  Mac,
                                  sizeof (Mac)
                                  )
         ))
  {
    MacValid = TRUE;
  }

  //
  // First pass: collect ethernet alias paths without modifying the DTB so
  // that property offsets remain valid throughout the walk (O(n) instead of
  // the previous O(n²) restart-from-head approach).
  //
  AliasesOff = fdt_path_offset (Fdt, "/aliases");
  if (AliasesOff >= 0) {
    for (Offset = fdt_first_property_offset (Fdt, AliasesOff);
         Offset >= 0 && PathCount < (INT32)ARRAY_SIZE (EtherPaths);
         Offset = fdt_next_property_offset (Fdt, Offset))
    {
      Path = fdt_getprop_by_offset (Fdt, Offset, &Name, NULL);
      if (AsciiStrnCmp (Name, "ethernet", 8) == 0) {
        AsciiStrCpyS (EtherPaths[PathCount], sizeof (EtherPaths[PathCount]), Path);
        PathCount++;
      }
    }
  }

  //
  // Second pass: assign MACs.  fdt_path_offset() re-resolves each path after
  // any DTB modifications made by fdt_setprop(), so saved string paths remain
  // valid even as the blob shifts.
  //
  for (I = 0, N = 0; I < PathCount; I++) {
    NodeOff = fdt_path_offset (Fdt, EtherPaths[I]);
    if (NodeOff < 0) {
      continue;
    }

    Status = fdt_getprop (Fdt, NodeOff, "status", NULL);
    if (Status && !AsciiStrCmp (Status, "disabled")) {
      continue;
    }

    if (MacValid) {
      IncreaseEthaddr (Mac, MacTemp, N);
      N++;
    } else {
      GenerateRandomEthaddr (MacTemp);
    }

    fdt_setprop (Fdt, NodeOff, "mac-address", MacTemp, 6);
    fdt_setprop (Fdt, NodeOff, "local-mac-address", MacTemp, 6);
  }
}

//
// compatible is a NUL-separated list of strings.
//
STATIC
BOOLEAN
FdtCompatibleListContains (
  IN CONST CHAR8  *Compatible,
  IN INT32        Length,
  IN CONST CHAR8  *Name
  )
{
  INT32  Offset = 0;
  INT32  StringLength;

  while (Offset < Length) {
    StringLength = AsciiStrLen (Compatible + Offset);
    if ((StringLength > 0) && (AsciiStrCmp (Compatible + Offset, Name) == 0)) {
      return TRUE;
    }

    Offset += StringLength + 1;
  }

  return FALSE;
}

STATIC
UINT32
FdtNextPhandle (
  IN VOID  *Fdt
  )
{
  CONST UINT8  *Prop;
  INT32        NodeOff, Len, Depth;
  UINT32       Max, Value;

  Max = 0;
  for (NodeOff = fdt_next_node (Fdt, -1, &Depth);
       NodeOff >= 0;
       NodeOff = fdt_next_node (Fdt, NodeOff, &Depth))
  {
    Prop = fdt_getprop (Fdt, NodeOff, "phandle", &Len);
    if ((Prop != NULL) && (Len == (INT32)sizeof (UINT32))) {
      Value = ((UINT32)Prop[0] << 24) | ((UINT32)Prop[1] << 16) |
              ((UINT32)Prop[2] << 8) | (UINT32)Prop[3];
      if (Value > Max) {
        Max = Value;
      }
    }
  }

  return Max + 1;
}

//
// Pack an address/size pair with the cells the given parent node declares
// for its children. Returns the packed length, or -1 on unsupported cells.
//
STATIC
INT32
FdtPackRegAt (
  IN CONST VOID  *Fdt,
  IN INT32       ParentOff,
  OUT VOID       *Buf,
  IN UINT64      Address,
  IN UINT64      Size
  )
{
  INT32  AddressCells = fdt_address_cells (Fdt, ParentOff);
  INT32  SizeCells    = fdt_size_cells (Fdt, ParentOff);
  CHAR8  *P           = Buf;

  if ((AddressCells < 1) || (AddressCells > 2) ||
      (SizeCells < 1) || (SizeCells > 2))
  {
    return -1;
  }

  if (AddressCells == 2) {
    *(fdt64_t *)P = cpu_to_fdt64 (Address);
  } else {
    *(fdt32_t *)P = cpu_to_fdt32 (Address);
  }

  P += 4 * AddressCells;

  if (SizeCells == 2) {
    *(fdt64_t *)P = cpu_to_fdt64 (Size);
  } else {
    *(fdt32_t *)P = cpu_to_fdt32 (Size);
  }

  P += 4 * SizeCells;

  return P - (CHAR8 *)Buf;
}

//
// Describe the GOP framebuffer to the kernel as a simple-framebuffer node
// under /chosen, backed by a /reserved-memory region, so the kernel's early
// display driver can keep the display pipeline (whose clocks the node
// references) alive from the earliest boot point until the real display
// driver claims it. Without the node, the framebuffer is only described by
// the EFI screen_info, which carries no clock information: the generic
// kernel then gates the firmware's pipeline clocks as unused and the early
// scanout dies until the display driver re-enables it.
//
// The memory is described through a /reserved-memory region referenced by
// a memory-region phandle, like the kernel's own simple-framebuffer users:
// a plain reg property under /chosen does not survive the kernel's address
// translation (children of non-bus nodes), and the node is rebuilt from
// live GOP state on every fixup. Only created when the firmware actually
// lit a display: a headless boot keeps the devicetree unchanged.
//
STATIC
VOID
UpdateFramebufferNode (
  IN VOID  *Fdt
  )
{
  EFI_GRAPHICS_OUTPUT_PROTOCOL         *Gop;
  EFI_GRAPHICS_OUTPUT_MODE_INFORMATION *Info;
  CONST VOID                           *DpuClocks;
  CONST CHAR8                          *Compatible, *Format, *NodeStatus;
  EFI_STATUS                           Status;
  UINT8                                Clocks[128];
  CHAR8                                Reg[16];
  INT32                                ClocksLength;
  INT32                                ClkLen, CompatLen;
  INT32                                ChosenOff, RsvOff, FbRsvOff, FbOff, SocOff, NodeOff;
  INT32                                RegLength, Ret;
  UINT32                               Phandle;

  Status = gBS->LocateProtocol (&gEfiGraphicsOutputProtocolGuid, NULL, (VOID **)&Gop);
  if (EFI_ERROR (Status) || (Gop->Mode == NULL) || (Gop->Mode->Info == NULL)) {
    return;
  }

  Info = Gop->Mode->Info;

  switch (Info->PixelFormat) {
    case PixelRedGreenBlueReserved8BitPerColor:
      Format = "x8b8g8r8";
      break;
    case PixelBlueGreenRedReserved8BitPerColor:
      Format = "x8r8g8b8";
      break;
    default:
      // Bit-mask and BLT-only formats have no direct simplefb representation.
      return;
  }

  //
  // The framebuffer memory: a /reserved-memory region, referenced from the
  // /chosen node by a memory-region phandle.
  //
  RsvOff = fdt_path_offset (Fdt, "/reserved-memory");
  if (RsvOff < 0) {
    RsvOff = fdt_add_subnode (Fdt, 0, "reserved-memory");
    if (RsvOff < 0) {
      DEBUG ((DEBUG_WARN, "add reserved-memory node fail(%a).\n", fdt_strerror (RsvOff)));
      return;
    }

    fdt_setprop_u32 (Fdt, RsvOff, "#address-cells", 2);
    fdt_setprop_u32 (Fdt, RsvOff, "#size-cells", 2);
    fdt_setprop (Fdt, RsvOff, "ranges", "", 0);
  }

  FbRsvOff = fdt_subnode_offset (Fdt, RsvOff, "framebuffer");
  if (FbRsvOff >= 0) {
    fdt_del_node (Fdt, FbRsvOff);
  }

  FbRsvOff = fdt_add_subnode (Fdt, RsvOff, "framebuffer");
  if (FbRsvOff < 0) {
    DEBUG ((DEBUG_WARN, "add framebuffer reserved-memory node fail(%a).\n", fdt_strerror (FbRsvOff)));
    return;
  }

  RegLength = FdtPackRegAt (Fdt, RsvOff, Reg, Gop->Mode->FrameBufferBase, Gop->Mode->FrameBufferSize);
  if (RegLength < 0) {
    return;
  }

  fdt_setprop (Fdt, FbRsvOff, "reg", Reg, RegLength);

  Phandle = FdtNextPhandle (Fdt);
  fdt_setprop_u32 (Fdt, FbRsvOff, "phandle", Phandle);

  //
  // The /chosen node the kernel's framebuffer arbitration looks for.
  // Resolved only now: libfdt offsets do not survive tree mutations, and
  // the reserved-memory insertion above is a root-level mutation that
  // shifts every later node. An offset resolved before it goes stale.
  //
  ChosenOff = fdt_path_offset (Fdt, "/chosen");
  if (ChosenOff < 0) {
    return;
  }

  FbOff = fdt_subnode_offset (Fdt, ChosenOff, "framebuffer");
  if (FbOff >= 0) {
    fdt_del_node (Fdt, FbOff);
  }

  FbOff = fdt_add_subnode (Fdt, ChosenOff, "framebuffer");
  if (FbOff < 0) {
    DEBUG ((DEBUG_WARN, "add framebuffer node fail(%a).\n", fdt_strerror (FbOff)));
    return;
  }

  fdt_setprop (Fdt, FbOff, "compatible", "simple-framebuffer", sizeof ("simple-framebuffer"));
  fdt_setprop_u32 (Fdt, FbOff, "width", Info->HorizontalResolution);
  fdt_setprop_u32 (Fdt, FbOff, "height", Info->VerticalResolution);
  fdt_setprop_u32 (Fdt, FbOff, "stride", Info->PixelsPerScanLine * 4);
  fdt_setprop (Fdt, FbOff, "format", Format, AsciiStrLen (Format) + 1);
  fdt_setprop_u32 (Fdt, FbOff, "memory-region", Phandle);

  //
  // Reference the display pipelines' own clocks, so the kernel holds the
  // very clock objects its display driver will later claim. The clocks of
  // every available (non-disabled) Saturn DPU are included.
  //
  ClocksLength = 0;
  SocOff = fdt_path_offset (Fdt, "/soc");
  if (SocOff >= 0) {
    fdt_for_each_subnode (NodeOff, Fdt, SocOff) {
      Compatible = fdt_getprop (Fdt, NodeOff, "compatible", &CompatLen);
      if ((Compatible == NULL) ||
          !FdtCompatibleListContains (Compatible, CompatLen, "spacemit,k3-saturn-dpu"))
      {
        continue;
      }

      NodeStatus = fdt_getprop (Fdt, NodeOff, "status", NULL);
      if ((NodeStatus != NULL) && (AsciiStrCmp (NodeStatus, "disabled") == 0)) {
        continue;
      }

      DpuClocks = fdt_getprop (Fdt, NodeOff, "clocks", &ClkLen);
      if ((DpuClocks == NULL) || (ClkLen <= 0) ||
          ((ClocksLength + ClkLen) > (INT32)sizeof (Clocks)))
      {
        continue;
      }

      CopyMem (Clocks + ClocksLength, DpuClocks, ClkLen);
      ClocksLength += ClkLen;
    }

    if (ClocksLength > 0) {
      Ret = fdt_setprop (Fdt, FbOff, "clocks", Clocks, ClocksLength);
      if (Ret < 0) {
        DEBUG ((DEBUG_WARN, "set framebuffer clocks fail(%a).\n", fdt_strerror (Ret)));
      }
    }
  }

  DEBUG ((
    DEBUG_INFO,
    "Framebuffer node: %dx%d, stride %d, 0x%lx+0x%lx\n",
    Info->HorizontalResolution,
    Info->VerticalResolution,
    Info->PixelsPerScanLine * 4,
    Gop->Mode->FrameBufferBase,
    Gop->Mode->FrameBufferSize
    ));
}

STATIC
VOID
UpdateMemoryNode (
  IN VOID  *Fdt
  )
{
  EFI_PEI_HOB_POINTERS  Hob;
  INT32                 Offset, Ret, Length;
  UINT64                MemBase, MemSize;
  CHAR8                 MemoryInfo[64];

  /* delete memory node before add new memory node. */
  do {
    Offset = fdt_subnode_offset (Fdt, 0, "memory");
    if (Offset >= 0) {
      fdt_del_node (Fdt, Offset);
    }
  } while (Offset >= 0);

  //
  // Get the system memory bank info from memory hobs
  //
  Hob.Raw = GetFirstHob (EFI_HOB_TYPE_RESOURCE_DESCRIPTOR);
  ASSERT (Hob.Raw != NULL);
  while ((Hob.Raw != NULL) && (!END_OF_HOB_LIST (Hob))) {
    if (Hob.ResourceDescriptor->ResourceType == EFI_RESOURCE_SYSTEM_MEMORY) {
      // add memory node
      MemBase = Hob.ResourceDescriptor->PhysicalStart;
      MemSize = Hob.ResourceDescriptor->ResourceLength;
      DEBUG ((DEBUG_INFO, "Memory node: base=0x%lx, size=0x%lx\n", MemBase, MemSize));

      SetMem (MemoryInfo, sizeof (MemoryInfo), 0);
      AsciiSPrint (MemoryInfo, sizeof (MemoryInfo), "memory@0x%lx", MemBase);
      Offset = fdt_add_subnode (Fdt, 0, MemoryInfo);
      Ret    = fdt_setprop (Fdt, Offset, "device_type", "memory", sizeof ("memory"));
      if (Ret < 0) {
        DEBUG ((DEBUG_WARN, "Set device_type fail(%a).\n", fdt_strerror (Ret)));
        break;
      }

      SetMem (MemoryInfo, sizeof (MemoryInfo), 0);
      Length = FdtPackReg (Fdt, MemoryInfo, MemBase, MemSize);

      Ret = fdt_setprop (Fdt, Offset, "reg", MemoryInfo, Length);
      if (Ret < 0) {
        DEBUG ((DEBUG_WARN, "Set reg fail(%a).\n", fdt_strerror (Ret)));
        break;
      }
    }

    Hob.Raw = GET_NEXT_HOB (Hob);
    Hob.Raw = GetNextHob (EFI_HOB_TYPE_RESOURCE_DESCRIPTOR, Hob.Raw);
  }
}

STATIC
VOID
UpdatePlatformInfo (
  IN VOID  *Fdt
  )
{
  EFI_STATUS  Status;
  UINT32      Value;
  INT32       NodeOff, Ret;

  Value  = 0;
  Status = mPlatformInfoProtocol->GetPlatformInfo (
                                    mPlatformInfoProtocol,
                                    "wafer_id",
                                    &Value,
                                    sizeof (Value)
                                    );
  if (!EFI_ERROR (Status)) {
    Ret = fdt_setprop_u32 (Fdt, 0, "wafer-id", Value);
    if (Ret < 0) {
      DEBUG ((DEBUG_WARN, "Set wafer-id fail(%a).\n", fdt_strerror (Ret)));
    }
  }

  Value  = 0;
  Status = mPlatformInfoProtocol->GetPlatformInfo (
                                    mPlatformInfoProtocol,
                                    "product_id",
                                    &Value,
                                    sizeof (Value)
                                    );
  if (!EFI_ERROR (Status)) {
    Ret = fdt_setprop_u32 (Fdt, 0, "product-id", Value);
    if (Ret < 0) {
      DEBUG ((DEBUG_WARN, "Set product-id fail(%a).\n", fdt_strerror (Ret)));
    }
  }

  Value  = 0;
  Status = mPlatformInfoProtocol->GetPlatformInfo (
                                    mPlatformInfoProtocol,
                                    "svt_dro",
                                    &Value,
                                    sizeof (Value)
                                    );
  if (!EFI_ERROR (Status)) {
    NodeOff = fdt_path_offset (Fdt, "/cpus");
    if (NodeOff >= 0) {
      Ret = fdt_setprop_u32 (Fdt, NodeOff, "svt-dro", Value);
      if (Ret < 0) {
        DEBUG ((DEBUG_WARN, "Set svt-dro fail(%a).\n", fdt_strerror (Ret)));
      }
    }
  }
}

#define K3_PCIE_PHY_TYPE  2  // PHY_TYPE_PCIE in the DT binding

/**
  Test whether a node has the specified DT status string.

  @param[in] Fdt    Device tree blob to inspect.
  @param[in] Node   libfdt node offset within Fdt.
  @param[in] Value  NUL-terminated status string to match exactly.

  @retval TRUE   The status property matches Value, including its terminator.
  @retval FALSE  The property is absent, malformed, or different.
**/
STATIC
BOOLEAN
FdtStatusIs (
  IN CONST VOID   *Fdt,
  IN INT32        Node,
  IN CONST CHAR8  *Value
  )
{
  CONST VOID  *Data;
  INT32       Length;
  UINTN       Size;

  Data = fdt_getprop (Fdt, Node, "status", &Length);
  Size = AsciiStrSize (Value);
  return (Data != NULL) && (Length == (INT32)Size) && (CompareMem (Data, Value, Size) == 0);
}

/**
  Test whether a DT node is enabled using the standard status convention.

  @param[in] Fdt   Device tree blob to inspect.
  @param[in] Node  libfdt node offset within Fdt.

  @retval TRUE   Status is absent, "okay", or "ok".
  @retval FALSE  The node is disabled or its status cannot be read.
**/
STATIC
BOOLEAN
FdtNodeIsAvailable (
  IN CONST VOID  *Fdt,
  IN INT32       Node
  )
{
  INT32  Length;

  return ((fdt_getprop (Fdt, Node, "status", &Length) == NULL) && (Length == -FDT_ERR_NOTFOUND)) ||
         FdtStatusIs (Fdt, Node, "okay") || FdtStatusIs (Fdt, Node, "ok");
}

/**
  Find a unique K3 PCIe host by its APMU system controller and register offset.

  The host's spacemit,apmu cells identify its control registers, unlike the
  combo PHY's property of the same name, which describes the lane layout.

  @param[in] Fdt             Device tree blob to search.
  @param[in] ApmuPhandle     Phandle of the APMU system controller.
  @param[in] RegisterOffset  Host control register offset from the APMU base.

  @return The host's libfdt node offset, or a negative libfdt error if the
          match is missing, ambiguous, or the search fails.
**/
STATIC
INT32
FindK3PcieHost (
  IN CONST VOID  *Fdt,
  IN UINT32      ApmuPhandle,
  IN UINT32      RegisterOffset
  )
{
  INT32          Node;
  INT32          Found;
  INT32          Length;
  CONST fdt32_t  *Data;

  Found = -FDT_ERR_NOTFOUND;
  Node  = -1;
  while ((Node = fdt_node_offset_by_compatible (Fdt, Node, "spacemit,k3-pcie")) >= 0) {
    Data = fdt_getprop (Fdt, Node, "spacemit,apmu", &Length);
    if ((Data != NULL) && (Length == 2 * sizeof (*Data)) &&
        (fdt32_to_cpu (Data[0]) == ApmuPhandle) &&
        (fdt32_to_cpu (Data[1]) == RegisterOffset))
    {
      if (Found >= 0) {
        return -FDT_ERR_BADVALUE;
      }

      Found = Node;
    }
  }

  return (Node == -FDT_ERR_NOTFOUND) ? Found : Node;
}

/**
  Find the root port used by the Linux K3 PCIe host driver.

  The driver selects the host's first enabled child. Require that child
  to be a pcie@ node; its phys property assigns PHYs to this host.

  @param[in] Fdt   Device tree blob to search.
  @param[in] Host  libfdt node offset of the PCIe host controller.

  @return The root port's libfdt node offset, or a negative libfdt error if
          no suitable child is found.
**/
STATIC
INT32
FindK3PcieRootPort (
  IN CONST VOID  *Fdt,
  IN INT32       Host
  )
{
  INT32        Node;
  CONST CHAR8  *Name;

  // The host driver uses the first available child as the root port.
  for (Node = fdt_first_subnode (Fdt, Host); Node >= 0; Node = fdt_next_subnode (Fdt, Node)) {
    if (FdtNodeIsAvailable (Fdt, Node)) {
      Name = fdt_get_name (Fdt, Node, NULL);
      return ((Name != NULL) && (AsciiStrnCmp (Name, "pcie@", 5) == 0)) ? Node : -FDT_ERR_BADVALUE;
    }
  }

  return Node;
}

/**
  Describe the Pico-ITX M-key x2 and B-key x2 routing in the OS device tree.

  Each combo PHY supplies two PCIe lanes. The unsplit DT assigns PHYs 0
  and 1 to Port A (M-key x4). Move PHY 1 to Port B (B-key), enable that
  host, and set the combo PHY's lane-layout bit consumed by Linux. Validate
  the topology and save the optional PHY name before editing in place.
  This function does not read the routing GPIO or program hardware.

  The input DT must describe the unsplit topology as follows:
  - An enabled spacemit,k3-combo-phy node with a phandle, #phy-cells = <2>,
    and spacemit,apmu = <APMU-phandle layout>. The APMU phandle must resolve
    to a node and layout bit 4 must select lane-share mode. If layout bit 3
    already selects split mode, return without modifying the DT.
  - Two distinct spacemit,k3-pcie hosts with spacemit,apmu = <APMU-phandle
    register-offset>, matching PortARegister and PortBRegister. Port A is
    enabled and Port B has status = "disabled".
  - Each host's first enabled child is a pcie@ root port. Port A's phys is
    <combo-phandle 0 2>, <combo-phandle 1 2>, where 2 means PHY_TYPE_PCIE.
    Port B's phys is absent or <combo-phandle 1 2>. Existing host resources
    and board wiring must be sufficient for Linux to bring up Port B;
    this function creates no nodes and adds no clocks, resets, or supplies.
  - Port A's num-lanes, if present, is <4>. Its optional phy-names contains
    two NUL-terminated strings, in the same order as phys.

  @param[in,out] Fdt        Writable DTB expanded by the fixup protocol, with
                           space to add Port B's phys property if absent.
  @param[in] PortARegister  Port A control register offset from the APMU base.
  @param[in] PortBRegister  Port B control register offset from the APMU base.

  @retval 0  The split was applied or the DT already selects split mode.
  @return A negative libfdt error for unexpected topology, insufficient
          space, allocation failure, or a property update failure.
**/
STATIC
INT32
SplitPicoItxPcieLanes (
  IN OUT VOID    *Fdt,
  IN     UINT32  PortARegister,
  IN     UINT32  PortBRegister
  )
{
  INT32          Combo;
  INT32          HostA;
  INT32          HostB;
  INT32          RootA;
  INT32          RootB;
  INT32          Length;
  INT32          Result;
  CONST fdt32_t  *Data;
  CONST CHAR8    *PhyName;
  CHAR8          *FirstPhyName;
  fdt32_t        Apmu[2];
  fdt32_t        Phy[2][3];
  UINT32         Phandle;
  UINT32         Layout;
  UINT32         StructSize;
  INT32          OffsetDelta;
  BOOLEAN        AddPortBPhy;
  BOOLEAN        SetNumLanes;

  Combo = fdt_node_offset_by_compatible (Fdt, -1, "spacemit,k3-combo-phy");
  if (Combo < 0) {
    return Combo;
  }

  Phandle = fdt_get_phandle (Fdt, Combo);
  Data    = fdt_getprop (Fdt, Combo, "#phy-cells", &Length);
  if (!FdtNodeIsAvailable (Fdt, Combo) || (Phandle == 0) || (Data == NULL) ||
      (Length != sizeof (*Data)) || (fdt32_to_cpu (*Data) != 2))
  {
    return -FDT_ERR_BADVALUE;
  }

  Data = fdt_getprop (Fdt, Combo, "spacemit,apmu", &Length);
  if ((Data == NULL) || (Length != sizeof (Apmu))) {
    return -FDT_ERR_BADVALUE;
  }

  CopyMem (Apmu, Data, sizeof (Apmu));
  Layout = fdt32_to_cpu (Apmu[1]);
  if ((Layout & BIT3) != 0) {
    return 0;
  }

  if (((Layout & BIT4) == 0) || (fdt_node_offset_by_phandle (Fdt, fdt32_to_cpu (Apmu[0])) < 0)) {
    return -FDT_ERR_BADVALUE;
  }

  HostA = FindK3PcieHost (Fdt, fdt32_to_cpu (Apmu[0]), PortARegister);
  HostB = FindK3PcieHost (Fdt, fdt32_to_cpu (Apmu[0]), PortBRegister);
  if ((HostA < 0) || (HostB < 0)) {
    return -FDT_ERR_NOTFOUND;
  }

  if (!FdtNodeIsAvailable (Fdt, HostA) || !FdtStatusIs (Fdt, HostB, "disabled")) {
    return -FDT_ERR_BADVALUE;
  }

  RootA = FindK3PcieRootPort (Fdt, HostA);
  RootB = FindK3PcieRootPort (Fdt, HostB);
  if ((RootA < 0) || (RootB < 0)) {
    return -FDT_ERR_NOTFOUND;
  }

  Phy[0][0] = cpu_to_fdt32 (Phandle);
  Phy[0][1] = cpu_to_fdt32 (0);
  Phy[0][2] = cpu_to_fdt32 (K3_PCIE_PHY_TYPE);
  Phy[1][0] = Phy[0][0];
  Phy[1][1] = cpu_to_fdt32 (1);
  Phy[1][2] = Phy[0][2];

  Data = fdt_getprop (Fdt, RootA, "phys", &Length);
  if ((Data == NULL) || (Length != sizeof (Phy)) || (CompareMem (Data, Phy, sizeof (Phy)) != 0)) {
    return -FDT_ERR_BADVALUE;
  }

  Data = fdt_getprop (Fdt, RootB, "phys", &Length);
  AddPortBPhy = (Data == NULL) && (Length == -FDT_ERR_NOTFOUND);
  if (!AddPortBPhy &&
      ((Data == NULL) || (Length != sizeof (Phy[1])) || (CompareMem (Data, Phy[1], sizeof (Phy[1])) != 0)))
  {
    return -FDT_ERR_BADVALUE;
  }

  Data        = fdt_getprop (Fdt, HostA, "num-lanes", &Length);
  SetNumLanes = (Data != NULL);
  if (SetNumLanes ? ((Length != sizeof (*Data)) || (fdt32_to_cpu (*Data) != 4)) :
                    (Length != -FDT_ERR_NOTFOUND))
  {
    return -FDT_ERR_BADVALUE;
  }

  // Validate the optional names and save PHY 0's name before editing the DT.
  FirstPhyName = NULL;
  Result       = fdt_stringlist_count (Fdt, RootA, "phy-names");
  if (Result == 2) {
    PhyName = fdt_stringlist_get (Fdt, RootA, "phy-names", 0, &Length);
    if (PhyName == NULL) {
      return Length;
    }

    FirstPhyName = AllocateCopyPool (Length + 1, PhyName);
    if (FirstPhyName == NULL) {
      return -FDT_ERR_NOSPACE;
    }
  } else if (Result != -FDT_ERR_NOTFOUND) {
    return -FDT_ERR_BADVALUE;
  }

  // The protocol has expanded the DTB. Add the only growing property
  // first, so a lack of space cannot leave the original routing changed.
  if (AddPortBPhy) {
    StructSize = fdt_size_dt_struct (Fdt);
    Result     = fdt_setprop (Fdt, RootB, "phys", Phy[1], sizeof (Phy[1]));
    if (Result != 0) {
      if (FirstPhyName != NULL) {
        FreePool (FirstPhyName);
      }

      return Result;
    }

    // The insertion is inside RootB, after the Port B host's offset.
    OffsetDelta = (INT32)(fdt_size_dt_struct (Fdt) - StructSize);
    if (Combo > RootB) {
      Combo += OffsetDelta;
    }

    if (HostA > RootB) {
      HostA += OffsetDelta;
    }

    if (RootA > RootB) {
      RootA += OffsetDelta;
    }
  }

  Apmu[1] = cpu_to_fdt32 (Layout | BIT3);
  Result  = fdt_setprop_inplace (Fdt, Combo, "spacemit,apmu", Apmu, sizeof (Apmu));
  if ((Result == 0) && SetNumLanes) {
    Result = fdt_setprop_inplace_u32 (Fdt, HostA, "num-lanes", 2);
  }

  // Shrink existing properties from the highest node offset first so that
  // each remaining edit can use the offset validated above.
  if ((Result == 0) && (HostB > RootA)) {
    Result = fdt_setprop_string (Fdt, HostB, "status", "okay");
  }

  if (Result == 0) {
    Result = fdt_setprop (Fdt, RootA, "phys", Phy[0], sizeof (Phy[0]));
  }

  if (FirstPhyName != NULL) {
    if (Result == 0) {
      Result = fdt_setprop (Fdt, RootA, "phy-names", FirstPhyName, Length + 1);
    }

    FreePool (FirstPhyName);
  }

  if ((Result == 0) && (HostB < RootA)) {
    Result = fdt_setprop_string (Fdt, HostB, "status", "okay");
  }

  return Result;
}

/**
  Select the Pico-ITX PCIe DT topology from the board's lane-routing GPIO.

  Detect B-key drive population from GPIO 89 (MUX_CPU_M2B2). The B-key
  device's CFG0 signal controls the board's lane switches and is inverted
  onto this GPIO: high indicates the B-key route and triggers the update
  to Port A x2 plus Port B x2. Low leaves the M-key-only Port A x4 topology
  unchanged. This detects physical routing, not successful PCIe enumeration;
  split mode is selected even if the M-key slot is empty.

  Use the GPIO, polarity, and host register addresses from the PCIe PCDs.
  Require SKU 0 and root compatible spacemit,k3-pico-itx, plus the upstream
  K3 nodes and topology documented by SplitPicoItxPcieLanes(). Leave other
  boards, legacy DTs, and inactive or unreadable GPIOs alone.
  Linux reprograms the lane mux from the DT, so update the DT, not hardware.

  @param[in,out] Fdt  OS-supplied writable DTB expanded by the fixup protocol.
**/
STATIC
VOID
UpdatePicoItxPcieLaneMux (
  IN OUT VOID  *Fdt
  )
{
  CONST K3_PCIE_PORT_CONFIG_ARRAY  *Ports;
  CONST K3_PCIE_PORT_RESOURCE      *PortA;
  CONST K3_PCIE_PORT_RESOURCE      *PortB;
  EMBEDDED_GPIO                    *Gpio;
  EFI_STATUS                       Status;
  UINTN                            Level;
  UINT64                           ApmuBase;
  INT32                            Result;

  if ((LibPcdGetSku () != 0) ||
      (fdt_node_check_compatible (Fdt, 0, "spacemit,k3-pico-itx") != 0) ||
      (fdt_node_offset_by_compatible (Fdt, -1, "spacemit,k3-pcie") < 0) ||
      (fdt_node_offset_by_compatible (Fdt, -1, "spacemit,k3-combo-phy") < 0))
  {
    return;
  }

  Ports = PcdGetPtr (PcdK3PciePortConfigs);
  if ((Ports == NULL) || (Ports->Num < 2)) {
    return;
  }

  PortA    = &Ports->Port[0];
  PortB    = &Ports->Port[1];
  ApmuBase = PcdGet64 (PcdSpacemitAPMURegBase);
  if ((PortA->PortId != 0) || (PortB->PortId != 1) || (PortA->DeviceDetectGpio == 0) ||
      (ApmuBase == 0) || (PortA->AppBase < ApmuBase) || (PortB->AppBase < ApmuBase) ||
      (PortA->AppBase - ApmuBase > MAX_UINT32) || (PortB->AppBase - ApmuBase > MAX_UINT32))
  {
    return;
  }

  Status = gBS->LocateProtocol (&gEmbeddedGpioProtocolGuid, NULL, (VOID **)&Gpio);
  if (!EFI_ERROR (Status)) {
    Status = Gpio->Set (Gpio, PortA->DeviceDetectGpio, GPIO_MODE_INPUT);
  }

  if (!EFI_ERROR (Status)) {
    Status = Gpio->Get (Gpio, PortA->DeviceDetectGpio, &Level);
  }

  if (EFI_ERROR (Status)) {
    DEBUG ((DEBUG_WARN, "Pico-ITX PCIe: GPIO read failed: %r\n", Status));
    return;
  }

  if ((Level != 0) != (PortA->DeviceDetectActiveLevel != 0)) {
    return;
  }

  Result = SplitPicoItxPcieLanes (
             Fdt,
             (UINT32)(PortA->AppBase - ApmuBase),
             (UINT32)(PortB->AppBase - ApmuBase)
             );
  if (Result != 0) {
    DEBUG ((DEBUG_WARN, "Pico-ITX PCIe: DT fixup failed: %a\n", fdt_strerror (Result)));
  }
}

STATIC
EFI_STATUS
EFIFdtUpdate (
  IN UINTN   FdtFileAddr,
  OUT UINTN  *DtbSize
  )
{
  INTN  Error;
  VOID  *Fdt;

  Fdt   = (VOID *)(UINTN)FdtFileAddr;
  Error = fdt_check_header (Fdt);
  if (0 != Error) {
    DEBUG ((DEBUG_ERROR, "ERROR: Device Tree header not valid (%a)\n", fdt_strerror (Error)));
    return EFI_INVALID_PARAMETER;
  }

  UpdateSerialNumber (Fdt);
  UpdatePartNumber (Fdt);
  UpdateMacAddr (Fdt);
  UpdateMemoryNode (Fdt);
  UpdateFramebufferNode (Fdt);
  UpdatePicoItxPcieLaneMux (Fdt);
  UpdatePlatformInfo (Fdt);

  *DtbSize = (UINTN)fdt_totalsize (Fdt);
  return EFI_SUCCESS;
}

STATIC
EFI_STATUS
ApplyDeviceTreeFixups (
  IN OUT VOID    *Dtb,
  IN OUT UINTN   *BufferSize,
  IN     UINT32  Flags
  )
{
  UINTN  RequiredSize;
  UINTN  TotalSize;

  DEBUG ((DEBUG_VERBOSE, "Dtb address: %p, %d", Dtb, Flags));

  if (!Dtb || !BufferSize || (Flags & ~EFI_DT_ALL)) {
    return EFI_INVALID_PARAMETER;
  }

  if ((*BufferSize < FDT_V1_SIZE) || (fdt_magic (Dtb) != FDT_MAGIC)) {
    return EFI_INVALID_PARAMETER;
  }

  TotalSize = fdt_totalsize (Dtb);
  if (TotalSize > *BufferSize) {
    *BufferSize = TotalSize;
    return EFI_BUFFER_TOO_SMALL;
  }

  if ((TotalSize < FDT_V17_SIZE) || (fdt_check_header (Dtb) != 0)) {
    return EFI_INVALID_PARAMETER;
  }

  if (Flags & EFI_DT_APPLY_FIXUPS) {
    // reserve more dtb space
    RequiredSize = (UINTN)fdt_off_dt_strings (Dtb) +
                   fdt_size_dt_strings (Dtb) + 0x4000;
    if (RequiredSize < TotalSize) {
      RequiredSize = TotalSize;
    }

    if (RequiredSize > *BufferSize) {
      *BufferSize = RequiredSize;
      return EFI_BUFFER_TOO_SMALL;
    }

    // Expand the DTB for libfdt's read-write operations.
    if ((*BufferSize > MAX_INT32) ||
        (fdt_open_into (Dtb, Dtb, (INT32)*BufferSize) != 0))
    {
      return EFI_INVALID_PARAMETER;
    }
    if (EFIFdtUpdate ((UINTN)Dtb, BufferSize)) {
      DEBUG ((DEBUG_ERROR, "failed to process device tree\n"));
      return EFI_INVALID_PARAMETER;
    }

    // set the correct size
    fdt_set_totalsize (Dtb, *BufferSize);
  }

  return EFI_SUCCESS;
}

STATIC EFI_DT_FIXUP_PROTOCOL   mFdtFixup;
STATIC EFI_DT_FIXUP_PROTOCOL2  mFdtFixup2;

STATIC
EFI_STATUS
EFIAPI
EfiDeviceTreeFixup (
  IN EFI_DT_FIXUP_PROTOCOL  *This,
  IN VOID                   *Dtb,
  OUT UINTN                 *BufferSize,
  IN UINT32                 Flags
  )
{
  if (This != &mFdtFixup) {
    return EFI_INVALID_PARAMETER;
  }

  return ApplyDeviceTreeFixups (Dtb, BufferSize, Flags);
}

STATIC
EFI_STATUS
EFIAPI
EfiDeviceTreeFixup2 (
  IN     EFI_DT_FIXUP_PROTOCOL2  *This,
  IN OUT VOID                    *Dtb,
  IN OUT UINTN                   *BufferSize
  )
{
  if (This != &mFdtFixup2) {
    return EFI_INVALID_PARAMETER;
  }

  return ApplyDeviceTreeFixups (Dtb, BufferSize, EFI_DT_APPLY_FIXUPS);
}

STATIC EFI_DT_FIXUP_PROTOCOL  mFdtFixup = {
  EFI_DT_FIXUP_PROTOCOL_REVISION,
  EfiDeviceTreeFixup
};

STATIC EFI_DT_FIXUP_PROTOCOL2  mFdtFixup2 = {
  EFI_DT_FIXUP_PROTOCOL_REVISION,
  EfiDeviceTreeFixup2
};

EFI_STATUS
EFIAPI
FdtFixupInitialize (
  IN EFI_HANDLE        ImageHandle,
  IN EFI_SYSTEM_TABLE  *SystemTable
  )
{
  EFI_STATUS  Status;

  Status = gBS->LocateProtocol (
                  &gSpacemitPlatformInfoProtocolGuid,
                  NULL,
                  (VOID **)&mPlatformInfoProtocol
                  );
  if (EFI_ERROR (Status)) {
    return Status;
  }

  ASSERT_PROTOCOL_ALREADY_INSTALLED (NULL, &gEfiFdtFixupProtocolGuid);
  ASSERT_PROTOCOL_ALREADY_INSTALLED (NULL, &gEfiFdtFixupProtocol2Guid);
  return gBS->InstallMultipleProtocolInterfaces (
                &mHandle,
                &gEfiFdtFixupProtocolGuid,
                &mFdtFixup,
                &gEfiFdtFixupProtocol2Guid,
                &mFdtFixup2,
                NULL
                );
}
