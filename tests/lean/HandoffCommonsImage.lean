/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import HandoffImage
import VerifiedCC.Target.ImageCommons

/-!
# The Handoff commons image fixture (generated; do not edit)

Written by `tests/handoff-fixtures/handoff-commons-image/regen.sh` (`gen.py`;
`regen.sh --check` regenerates it and compares, byte for byte): the
bytes of a static executable that GNU ld linked, with a link map, from
the compiled unit of `CompiledLoadedTests` (`void g(void); void f(void)
{ g(); }`, unit tag `u`) and the foreign startup code
`tests/handoff-fixtures/handoff-image/start.s`, with `objdump`'s listing of it;
the same for a position-independent executable (`ET_DYN`, with a program
interpreter; the `pie` definitions, issue #1179) that GNU ld linked from
the same two objects; the map and the two input objects; the unit's assembly as the driver
writes it, with its lean-cc unit note (`UnitRecord.noteAsm`,
`scripts/HandoffCommonsImageEmit.lean`); and the driver's evidence of the
link (`CheckImage.commonInputs`: the input witness and the replayed
object), with the unit replayed from its record and object
(`ReplaySrc.record`), as `lean-cc`'s checked link collects it for a link
with commons of ours. The
unit has no common: the fixture shows that the common check's hypotheses
can be met, not a common (issue #1167; a real common's fixture is
#1077's). Nothing runs either image. `HandoffCommonsTests` checks it, by
evaluation.

The tools (`tests/handoff-fixtures/handoff-commons-image/versions.txt`):

```
gcc: gcc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)
as: GNU assembler version 2.41-50.amzn2023.0.5
ld: GNU ld version 2.41-50.amzn2023.0.5
objdump: GNU objdump version 2.41-50.amzn2023.0.5
link: ld -m elf_x86_64 -static --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image
PIE link: ld -m elf_x86_64 -pie -dynamic-linker /lib64/ld-linux-x86-64.so.2 -z now --emit-relocs -z noseparate-code -Map=map.txt start.o u.o -o image
```
-/

namespace VerifiedCC.HandoffCommonsImage

open VerifiedCC.Target

/-- The image's bytes, in hex. -/
def imageHex : String :=
  "7f454c4602010100000000000000000002003e000100000088014000000000004000000000000000e012000000000000\
  0000000040003800050040000c000b000100000005000000000000000000000000004000000000000000400000000000\
  fc01000000000000fc010000000000000010000000000000010000000600000000100000000000000010400000000000\
  001040000000000000000000000000000000000000000000001000000000000004000000040000005801000000000000\
  5801400000000000580140000000000030000000000000003000000000000000080000000000000053e5746404000000\
  580100000000000058014000000000005801400000000000300000000000000030000000000000000800000000000000\
  51e574640600000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  1000000000000000040000002000000005000000474e5500010001c0040000000100000000000000020001c004000000\
  0100000000000000e80a00000031ffb83c0000000f05c34881ec88000000803c24004c8d1d0300000041ffe34c8d1d03\
  00000041ffe331c0e8d9ffffff4881c488000000c30000001400000000000000017a5200017810011b0c070890010000\
  180000001c000000afffffff2e00000000470e90015f0a470e08410b0000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  00000000000000000000000000000000040000006000000001000000564343007663632d756e69742d3130002f68616e\
  646f66662d636f6d6d6f6e732f752e63002f68616e646f66662d636f6d6d6f6e732f752e63002f007500623839323361\
  31326132313134356237000030000030004f300000000000000000003000300000000000000000000000000000000000\
  000000000000000000000000030001005801400000000000000000000000000000000000030002008801400000000000\
  00000000000000000000000003000400c801400000000000000000000000000000000000030006000010400000000000\
  000000000000000000000000030007000010400000000000000000000000000000000000030008000000000000000000\
  0000000000000000010000000400f1ff0000000000000000000000000000000005000000000002009701400000000000\
  0000000000000000140000001200020097014000000000002e0000000000000016000000120002009601400000000000\
  01000000000000002b0000001200020088014000000000000e0000000000000018000000100002008d01400000000000\
  000000000000000026000000100007000010400000000000000000000000000032000000100006000010400000000000\
  000000000000000039000000100007000010400000000000000000000000000000752e6f005f5f7663635f746578742e\
  4c767500660067005f5f7663635f656e765f726574005f5f6273735f7374617274005f6564617461005f656e64000000\
  89014000000000000400000009000000fcffffffffffffffb901400000000000040000000a000000fcffffffffffffff\
  e80140000000000002000000020000000f00000000000000002e73796d746162002e737472746162002e736873747274\
  6162002e6e6f74652e676e752e70726f7065727479002e72656c612e74657874002e72656c612e65685f6672616d6500\
  2e64617461002e627373002e6e6f74652e7663632e756e69740000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  1b0000000700000002000000000000005801400000000000580100000000000030000000000000000000000000000000\
  080000000000000000000000000000003300000001000000060000000000000088014000000000008801000000000000\
  3d000000000000000000000000000000010000000000000000000000000000002e000000040000004000000000000000\
  000000000000000030120000000000003000000000000000090000000200000008000000000000001800000000000000\
  3e000000010000000200000000000000c801400000000000c80100000000000034000000000000000000000000000000\
  080000000000000000000000000000003900000004000000400000000000000000000000000000006012000000000000\
  180000000000000009000000040000000800000000000000180000000000000048000000010000000300000000000000\
  001040000000000000100000000000000000000000000000000000000000000001000000000000000000000000000000\
  4e0000000800000003000000000000000010400000000000001000000000000000000000000000000000000000000000\
  010000000000000000000000000000005300000007000000000000000000000000000000000000000010000000000000\
  700000000000000000000000000000000400000000000000000000000000000001000000020000000000000000000000\
  0000000000000000701000000000000080010000000000000a0000000900000008000000000000001800000000000000\
  090000000300000000000000000000000000000000000000f0110000000000003e000000000000000000000000000000\
  010000000000000000000000000000001100000003000000000000000000000000000000000000007812000000000000\
  6200000000000000000000000000000001000000000000000000000000000000"

/-- The image. -/
def imageBytes : ByteArray := HandoffImage.ofHex imageHex

/-- The sha256 of `imageBytes`, as `regen.sh` recorded it. -/
def imageSha256 : String := "71f81123a79864fafe640909fbf111854d09a1db6015f9ff1fd37368cc2b5b8b"

/-- The file offset of the compiled `f`'s first byte in `imageBytes`. -/
def fOffset : Nat := 407

/-- The address of the compiled `f`'s first byte (its symbol's value). -/
def fAddr : Nat := 4194711

/-- `objdump -d -z -w --insn-width=16` of the image (`Disasm.listingArgs`),
in the C locale. -/
def listing : String := "\nimage:     file format elf64-x86-64\n\n\nDisassembly of section .text:\n\n0000000000400188 <_start>:\n  400188:\te8 0a 00 00 00                                  \tcall   400197 <f>\n\n000000000040018d <__vcc_env_ret>:\n  40018d:\t31 ff                                           \txor    %edi,%edi\n  40018f:\tb8 3c 00 00 00                                  \tmov    $0x3c,%eax\n  400194:\t0f 05                                           \tsyscall\n\n0000000000400196 <g>:\n  400196:\tc3                                              \tret\n\n0000000000400197 <f>:\n  400197:\t48 81 ec 88 00 00 00                            \tsub    $0x88,%rsp\n  40019e:\t80 3c 24 00                                     \tcmpb   $0x0,(%rsp)\n  4001a2:\t4c 8d 1d 03 00 00 00                            \tlea    0x3(%rip),%r11        # 4001ac <f+0x15>\n  4001a9:\t41 ff e3                                        \tjmp    *%r11\n  4001ac:\t4c 8d 1d 03 00 00 00                            \tlea    0x3(%rip),%r11        # 4001b6 <f+0x1f>\n  4001b3:\t41 ff e3                                        \tjmp    *%r11\n  4001b6:\t31 c0                                           \txor    %eax,%eax\n  4001b8:\te8 d9 ff ff ff                                  \tcall   400196 <g>\n  4001bd:\t48 81 c4 88 00 00 00                            \tadd    $0x88,%rsp\n  4001c4:\tc3                                              \tret\n"

/-- The link's map (`ld -Map`), which names its inputs relative to the
link directory. -/
def mapText : String := "\nMerging program properties\n\nUpdated property 0xc0010002 (0x1) to merge start.o (0x1) and u.o (0x0)\n\nDiscarded input sections\n\n .note.GNU-stack\n                0x0000000000000000        0x0 start.o\n .note.GNU-stack\n                0x0000000000000000        0x0 u.o\n .note.gnu.property\n                0x0000000000000000       0x30 u.o\n\nMemory Configuration\n\nName             Origin             Length             Attributes\n*default*        0x0000000000000000 0xffffffffffffffff\n\nLinker script and memory map\n\nLOAD start.o\nLOAD u.o\n                [!provide]                        PROVIDE (__executable_start = SEGMENT_START (\"text-segment\", 0x400000))\n                0x0000000000400158                . = (SEGMENT_START (\"text-segment\", 0x400000) + SIZEOF_HEADERS)\n\n.interp\n *(.interp)\n\n.note.gnu.property\n                0x0000000000400158       0x30\n .note.gnu.property\n                0x0000000000400158       0x30 start.o\n\n.note.gnu.build-id\n *(.note.gnu.build-id)\n\n.hash\n *(.hash)\n\n.gnu.hash\n *(.gnu.hash)\n\n.dynsym\n *(.dynsym)\n\n.dynstr\n *(.dynstr)\n\n.gnu.version\n *(.gnu.version)\n\n.gnu.version_d\n *(.gnu.version_d)\n\n.gnu.version_r\n *(.gnu.version_r)\n\n.rela.dyn       0x0000000000400188        0x0\n *(.rela.init)\n *(.rela.text .rela.text.* .rela.gnu.linkonce.t.*)\n *(.rela.fini)\n *(.rela.rodata .rela.rodata.* .rela.gnu.linkonce.r.*)\n *(.rela.data .rela.data.* .rela.gnu.linkonce.d.*)\n *(.rela.tdata .rela.tdata.* .rela.gnu.linkonce.td.*)\n *(.rela.tbss .rela.tbss.* .rela.gnu.linkonce.tb.*)\n *(.rela.ctors)\n *(.rela.dtors)\n *(.rela.got)\n .rela.got      0x0000000000400188        0x0 start.o\n *(.rela.bss .rela.bss.* .rela.gnu.linkonce.b.*)\n *(.rela.ldata .rela.ldata.* .rela.gnu.linkonce.l.*)\n *(.rela.lbss .rela.lbss.* .rela.gnu.linkonce.lb.*)\n *(.rela.lrodata .rela.lrodata.* .rela.gnu.linkonce.lr.*)\n *(.rela.ifunc)\n\n.rela.plt       0x0000000000400188        0x0\n *(.rela.plt)\n                [!provide]                        PROVIDE (__rela_iplt_start = .)\n *(.rela.iplt)\n .rela.iplt     0x0000000000400188        0x0 start.o\n                [!provide]                        PROVIDE (__rela_iplt_end = .)\n\n.relr.dyn\n *(.relr.dyn)\n\n.init\n *(SORT_NONE(.init))\n\n.plt            0x0000000000400188        0x0\n *(.plt)\n *(.iplt)\n .iplt          0x0000000000400188        0x0 start.o\n\n.plt.got\n *(.plt.got)\n\n.plt.sec\n *(.plt.sec)\n\n.text           0x0000000000400188       0x3d\n *(.text.unlikely .text.*_unlikely .text.unlikely.*)\n *(.text.exit .text.exit.*)\n *(.text.startup .text.startup.*)\n *(.text.hot .text.hot.*)\n *(SORT_BY_NAME(.text.sorted.*))\n *(.text .stub .text.* .gnu.linkonce.t.*)\n .text          0x0000000000400188        0xf start.o\n                0x0000000000400188                _start\n                0x000000000040018d                __vcc_env_ret\n                0x0000000000400196                g\n .text          0x0000000000400197       0x2e u.o\n                0x0000000000400197                f\n *(.gnu.warning)\n\n.fini\n *(SORT_NONE(.fini))\n                [!provide]                        PROVIDE (__etext = .)\n                [!provide]                        PROVIDE (_etext = .)\n                [!provide]                        PROVIDE (etext = .)\n\n.rodata\n *(.rodata .rodata.* .gnu.linkonce.r.*)\n\n.rodata1\n *(.rodata1)\n\n.eh_frame_hdr\n *(.eh_frame_hdr)\n *(.eh_frame_entry .eh_frame_entry.*)\n\n.eh_frame       0x00000000004001c8       0x34\n *(.eh_frame)\n .eh_frame      0x00000000004001c8       0x34 u.o\n                                         0x38 (size before relaxing)\n *(.eh_frame.*)\n\n.sframe\n *(.sframe)\n *(.sframe.*)\n\n.gcc_except_table\n *(.gcc_except_table .gcc_except_table.*)\n\n.gnu_extab\n *(.gnu_extab*)\n\n.exception_ranges\n *(.exception_ranges*)\n                0x0000000000401000                . = DATA_SEGMENT_ALIGN (CONSTANT (MAXPAGESIZE), CONSTANT (COMMONPAGESIZE))\n\n.eh_frame\n *(.eh_frame)\n *(.eh_frame.*)\n\n.sframe\n *(.sframe)\n *(.sframe.*)\n\n.gnu_extab\n *(.gnu_extab)\n\n.gcc_except_table\n *(.gcc_except_table .gcc_except_table.*)\n\n.exception_ranges\n *(.exception_ranges*)\n\n.tdata          0x0000000000401000        0x0\n                [!provide]                        PROVIDE (__tdata_start = .)\n *(.tdata .tdata.* .gnu.linkonce.td.*)\n\n.tbss\n *(.tbss .tbss.* .gnu.linkonce.tb.*)\n *(.tcommon)\n\n.preinit_array  0x0000000000401000        0x0\n                [!provide]                        PROVIDE (__preinit_array_start = .)\n *(.preinit_array)\n                [!provide]                        PROVIDE (__preinit_array_end = .)\n\n.init_array     0x0000000000401000        0x0\n                [!provide]                        PROVIDE (__init_array_start = .)\n *(SORT_BY_INIT_PRIORITY(.init_array.*) SORT_BY_INIT_PRIORITY(.ctors.*))\n *(.init_array EXCLUDE_FILE(*crtend?.o *crtend.o *crtbegin?.o *crtbegin.o) .ctors)\n                [!provide]                        PROVIDE (__init_array_end = .)\n\n.fini_array     0x0000000000401000        0x0\n                [!provide]                        PROVIDE (__fini_array_start = .)\n *(SORT_BY_INIT_PRIORITY(.fini_array.*) SORT_BY_INIT_PRIORITY(.dtors.*))\n *(.fini_array EXCLUDE_FILE(*crtend?.o *crtend.o *crtbegin?.o *crtbegin.o) .dtors)\n                [!provide]                        PROVIDE (__fini_array_end = .)\n\n.ctors\n *crtbegin.o(.ctors)\n *crtbegin?.o(.ctors)\n *(EXCLUDE_FILE(*crtend?.o *crtend.o) .ctors)\n *(SORT_BY_NAME(.ctors.*))\n *(.ctors)\n\n.dtors\n *crtbegin.o(.dtors)\n *crtbegin?.o(.dtors)\n *(EXCLUDE_FILE(*crtend?.o *crtend.o) .dtors)\n *(SORT_BY_NAME(.dtors.*))\n *(.dtors)\n\n.jcr\n *(.jcr)\n\n.data.rel.ro\n *(.data.rel.ro.local* .gnu.linkonce.d.rel.ro.local.*)\n *(.data.rel.ro .data.rel.ro.* .gnu.linkonce.d.rel.ro.*)\n\n.dynamic\n *(.dynamic)\n\n.got            0x0000000000401000        0x0\n *(.got)\n .got           0x0000000000401000        0x0 start.o\n *(.igot)\n                0x0000000000401000                . = DATA_SEGMENT_RELRO_END (., (SIZEOF (.got.plt) >= 0x18)?0x18:0x0)\n\n.got.plt        0x0000000000401000        0x0\n *(.got.plt)\n .got.plt       0x0000000000401000        0x0 start.o\n *(.igot.plt)\n .igot.plt      0x0000000000401000        0x0 start.o\n\n.data           0x0000000000401000        0x0\n *(.data .data.* .gnu.linkonce.d.*)\n .data          0x0000000000401000        0x0 start.o\n .data          0x0000000000401000        0x0 u.o\n\n.data1\n *(.data1)\n                0x0000000000401000                _edata = .\n                [!provide]                        PROVIDE (edata = .)\n                0x0000000000401000                . = .\n                0x0000000000401000                __bss_start = .\n\n.bss            0x0000000000401000        0x0\n *(.dynbss)\n *(.bss .bss.* .gnu.linkonce.b.*)\n .bss           0x0000000000401000        0x0 start.o\n .bss           0x0000000000401000        0x0 u.o\n *(COMMON)\n                0x0000000000401000                . = ALIGN ((. != 0x0)?0x8:0x1)\n\n.lbss\n *(.dynlbss)\n *(.lbss .lbss.* .gnu.linkonce.lb.*)\n *(LARGE_COMMON)\n                0x0000000000401000                . = ALIGN (0x8)\n                0x0000000000401000                . = SEGMENT_START (\"ldata-segment\", .)\n\n.lrodata\n *(.lrodata .lrodata.* .gnu.linkonce.lr.*)\n\n.ldata          0x0000000000401000        0x0\n *(.ldata .ldata.* .gnu.linkonce.l.*)\n                0x0000000000401000                . = ALIGN ((. != 0x0)?0x8:0x1)\n                0x0000000000401000                . = ALIGN (0x8)\n                0x0000000000401000                _end = .\n                [!provide]                        PROVIDE (end = .)\n                0x0000000000401000                . = DATA_SEGMENT_END (.)\n\n.stab\n *(.stab)\n\n.stabstr\n *(.stabstr)\n\n.stab.excl\n *(.stab.excl)\n\n.stab.exclstr\n *(.stab.exclstr)\n\n.stab.index\n *(.stab.index)\n\n.stab.indexstr\n *(.stab.indexstr)\n\n.comment\n *(.comment)\n\n.note.vcc.unit  0x0000000000000000       0x70\n .note.vcc.unit\n                0x0000000000000000       0x70 u.o\n\n.gnu.build.attributes\n *(.gnu.build.attributes .gnu.build.attributes.*)\n\n.debug\n *(.debug)\n\n.line\n *(.line)\n\n.debug_srcinfo\n *(.debug_srcinfo)\n\n.debug_sfnames\n *(.debug_sfnames)\n\n.debug_aranges\n *(.debug_aranges)\n\n.debug_pubnames\n *(.debug_pubnames)\n\n.debug_info\n *(.debug_info .gnu.linkonce.wi.*)\n\n.debug_abbrev\n *(.debug_abbrev)\n\n.debug_line\n *(.debug_line .debug_line.* .debug_line_end)\n\n.debug_frame\n *(.debug_frame)\n\n.debug_str\n *(.debug_str)\n\n.debug_loc\n *(.debug_loc)\n\n.debug_macinfo\n *(.debug_macinfo)\n\n.debug_weaknames\n *(.debug_weaknames)\n\n.debug_funcnames\n *(.debug_funcnames)\n\n.debug_typenames\n *(.debug_typenames)\n\n.debug_varnames\n *(.debug_varnames)\n\n.debug_pubtypes\n *(.debug_pubtypes)\n\n.debug_ranges\n *(.debug_ranges)\n\n.debug_addr\n *(.debug_addr)\n\n.debug_line_str\n *(.debug_line_str)\n\n.debug_loclists\n *(.debug_loclists)\n\n.debug_macro\n *(.debug_macro)\n\n.debug_names\n *(.debug_names)\n\n.debug_rnglists\n *(.debug_rnglists)\n\n.debug_str_offsets\n *(.debug_str_offsets)\n\n.debug_sup\n *(.debug_sup)\n\n.gnu.attributes\n *(.gnu.attributes)\n\n/DISCARD/\n *(.note.GNU-stack)\n *(.gnu_debuglink)\n *(.gnu.lto_*)\nOUTPUT(image elf64-x86-64)\n"

/-- The link's input object `start.o`, in hex. -/
def startObjHex : String :=
  "7f454c4602010100000000000000000001003e0001000000000000000000000000000000000000008801000000000000\
  0000000040000000000040000a000900e80000000031ffb83c0000000f05c300040000002000000005000000474e5500\
  020001c0040000000100000000000000010001c004000000010000000000000000000000000000000000000000000000\
  0000000000000000010000001200010000000000000000000e0000000000000008000000100000000000000000000000\
  00000000000000000a000000100001000500000000000000000000000000000018000000120001000e00000000000000\
  0100000000000000005f73746172740066005f5f7663635f656e765f7265740067000000000000000100000000000000\
  0400000002000000fcffffffffffffff002e73796d746162002e737472746162002e7368737472746162002e72656c61\
  2e74657874002e64617461002e627373002e6e6f74652e474e552d737461636b002e6e6f74652e676e752e70726f7065\
  727479000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000200000000100000006000000000000000000000000000000\
  40000000000000000f000000000000000000000000000000010000000000000000000000000000001b00000004000000\
  400000000000000000000000000000001801000000000000180000000000000007000000010000000800000000000000\
  18000000000000002600000001000000030000000000000000000000000000004f000000000000000000000000000000\
  0000000000000000010000000000000000000000000000002c0000000800000003000000000000000000000000000000\
  4f0000000000000000000000000000000000000000000000010000000000000000000000000000003100000001000000\
  000000000000000000000000000000004f00000000000000000000000000000000000000000000000100000000000000\
  000000000000000041000000070000000200000000000000000000000000000050000000000000003000000000000000\
  000000000000000008000000000000000000000000000000010000000200000000000000000000000000000000000000\
  800000000000000078000000000000000800000001000000080000000000000018000000000000000900000003000000\
  00000000000000000000000000000000f8000000000000001a0000000000000000000000000000000100000000000000\
  000000000000000011000000030000000000000000000000000000000000000030010000000000005400000000000000\
  000000000000000001000000000000000000000000000000"

/-- The link's input object `u.o`, in hex. -/
def unitObjHex : String :=
  "7f454c4602010100000000000000000001003e0001000000000000000000000000000000000000008002000000000000\
  0000000040000000000040000d000c004881ec88000000803c24004c8d1d0300000041ffe34c8d1d0300000041ffe331\
  c0e8000000004881c488000000c30000040000006000000001000000564343007663632d756e69742d3130002f68616e\
  646f66662d636f6d6d6f6e732f752e63002f68616e646f66662d636f6d6d6f6e732f752e63002f007500623839323361\
  31326132313134356237000030000030004f3000000000000000000030003000040000002000000005000000474e5500\
  020001c0040000000000000000000000010001c00400000001000000000000001400000000000000017a520001781001\
  1b0c0708900100001c0000001c000000000000002e00000000470e90015f0a470e08410b000000000000000000000000\
  000000000000000000000000000000000000000003000100000000000000000000000000000000000100000000000100\
  00000000000000000000000000000000100000001200010000000000000000002e000000000000001200000010000000\
  00000000000000000000000000000000005f5f7663635f746578742e4c76750066006700000000002200000000000000\
  0400000004000000fcffffffffffffff200000000000000002000000010000000000000000000000002e73796d746162\
  002e737472746162002e7368737472746162002e72656c612e74657874002e64617461002e627373002e6e6f74652e47\
  4e552d737461636b002e6e6f74652e7663632e756e6974002e6e6f74652e676e752e70726f7065727479002e72656c61\
  2e65685f6672616d65000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000020000000010000000600000000000000\
  000000000000000040000000000000002e00000000000000000000000000000001000000000000000000000000000000\
  1b0000000400000040000000000000000000000000000000d80100000000000018000000000000000a00000001000000\
  080000000000000018000000000000002600000001000000030000000000000000000000000000006e00000000000000\
  00000000000000000000000000000000010000000000000000000000000000002c000000080000000300000000000000\
  00000000000000006e000000000000000000000000000000000000000000000001000000000000000000000000000000\
  3100000001000000000000000000000000000000000000006e0000000000000000000000000000000000000000000000\
  010000000000000000000000000000004100000007000000000000000000000000000000000000007000000000000000\
  700000000000000000000000000000000400000000000000000000000000000050000000070000000200000000000000\
  0000000000000000e0000000000000003000000000000000000000000000000008000000000000000000000000000000\
  680000000100000002000000000000000000000000000000100100000000000038000000000000000000000000000000\
  08000000000000000000000000000000630000000400000040000000000000000000000000000000f001000000000000\
  18000000000000000a000000080000000800000000000000180000000000000001000000020000000000000000000000\
  0000000000000000480100000000000078000000000000000b0000000300000008000000000000001800000000000000\
  090000000300000000000000000000000000000000000000c00100000000000014000000000000000000000000000000\
  010000000000000000000000000000001100000003000000000000000000000000000000000000000802000000000000\
  7200000000000000000000000000000001000000000000000000000000000000"

/-- The unit's assembly, as the driver writes it, with its note. -/
def unitAsm : String := "\t.globl f\n\t.type f, @function\n\t.globl g\n\t.section .text,\"ax\",@progbits\n__vcc_text.Lvu:\nf:\n\t.cfi_startproc\n\tsubq $136, %rsp\n\t.cfi_def_cfa_offset 144\n\tcmpb $0, (%rsp)\n\tlea .Lvu_0_1(%rip), %r11\n\tjmp *%r11\n.Lvu_0_1:\n\tlea .Lvu_0_0(%rip), %r11\n\tjmp *%r11\n.Lvu_0_0:\n\txorl %eax, %eax\n\tcall g\n\t.cfi_remember_state\n\taddq $136, %rsp\n\t.cfi_def_cfa_offset 8\n\tret\n\t.cfi_restore_state\n.Lvu_0_end:\n\t.cfi_endproc\n\t.size f, .Lvu_0_end-f\n\t.size __vcc_text.Lvu, 0\n\t.section .note.GNU-stack,\"\",@progbits\n\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long 96\n\t.long 1\n\t.byte 86, 67, 67, 0\n\t.byte 118, 99, 99, 45, 117, 110, 105, 116, 45, 49, 48, 0, 47, 104, 97, 110\n\t.byte 100, 111, 102, 102, 45, 99, 111, 109, 109, 111, 110, 115, 47, 117, 46, 99\n\t.byte 0, 47, 104, 97, 110, 100, 111, 102, 102, 45, 99, 111, 109, 109, 111, 110\n\t.byte 115, 47, 117, 46, 99, 0, 47, 0, 117, 0, 98, 56, 57, 50, 51, 97\n\t.byte 49, 50, 97, 50, 49, 49, 52, 53, 98, 55, 0, 0, 48, 0, 0, 48\n\t.byte 0, 79, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 48, 0\n\t.balign 4\n"

/-- The input witness the driver collected (`CheckImage.commonInputs`). -/
def witness : CommonEvidence.InputWitness :=
  { inputs := [{ occ := 0,
                 name := "start.o",
                 notes := [],
                 secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
                          { name := ".text", type := 1, flags := 6, size := 15, align := 1 },
                          { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
                          { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
                          { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
                          { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
                          { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
                          { name := ".strtab", type := 3, flags := 0, size := 26, align := 1 },
                          { name := ".shstrtab", type := 3, flags := 0, size := 84, align := 1 }],
                 syms := [{ index := 1,
                            name := "_start",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 14 },
                          { index := 2,
                            name := "f",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                            size := 0 },
                          { index := 3,
                            name := "__vcc_env_ret",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 5,
                            size := 0 },
                          { index := 4,
                            name := "g",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 14,
                            size := 1 }] },
               { occ := 1,
                 name := "u.o",
                 notes := ["vcc-unit-10\x00/handoff-commons/u.c\x00/handoff-commons/u.c\x00/\x00u\x00b8923a12a21145b7\x00\x000\x00\x000\x00O0\x00\x00\x00\x00\x00\x00\x00\x00\x000\x000\x00"],
                 secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
                          { name := ".text", type := 1, flags := 6, size := 46, align := 1 },
                          { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
                          { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
                          { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
                          { name := ".note.vcc.unit", type := 7, flags := 0, size := 112, align := 4 },
                          { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
                          { name := ".eh_frame", type := 1, flags := 2, size := 56, align := 8 },
                          { name := ".rela.eh_frame", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
                          { name := ".strtab", type := 3, flags := 0, size := 20, align := 1 },
                          { name := ".shstrtab", type := 3, flags := 0, size := 114, align := 1 }],
                 syms := [{ index := 2,
                            name := "__vcc_text.Lvu",
                            bind := 0,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 0 },
                          { index := 3,
                            name := "f",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 46 },
                          { index := 4,
                            name := "g",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                            size := 0 }] }],
    rows := [{ name := ".note.GNU-stack", owner := "start.o", out := none, addr := 0, size := 0, stmt := none },
             { name := ".note.GNU-stack", owner := "u.o", out := none, addr := 0, size := 0, stmt := none },
             { name := ".note.gnu.property", owner := "u.o", out := none, addr := 0, size := 48, stmt := none },
             { name := ".note.gnu.property",
               owner := "start.o",
               out := some ".note.gnu.property",
               addr := 4194648,
               size := 48,
               stmt := none },
             { name := ".rela.got",
               owner := "start.o",
               out := some ".rela.dyn",
               addr := 4194696,
               size := 0,
               stmt := some (68, " *(.rela.got)") },
             { name := ".rela.iplt",
               owner := "start.o",
               out := some ".rela.plt",
               addr := 4194696,
               size := 0,
               stmt := some (79, " *(.rela.iplt)") },
             { name := ".iplt",
               owner := "start.o",
               out := some ".plt",
               addr := 4194696,
               size := 0,
               stmt := some (91, " *(.iplt)") },
             { name := ".text",
               owner := "start.o",
               out := some ".text",
               addr := 4194696,
               size := 15,
               stmt := some (106, " *(.text .stub .text.* .gnu.linkonce.t.*)") },
             { name := ".text",
               owner := "u.o",
               out := some ".text",
               addr := 4194711,
               size := 46,
               stmt := some (106, " *(.text .stub .text.* .gnu.linkonce.t.*)") },
             { name := ".eh_frame",
               owner := "u.o",
               out := some ".eh_frame",
               addr := 4194760,
               size := 52,
               stmt := some (132, " *(.eh_frame)") },
             { name := ".got",
               owner := "start.o",
               out := some ".got",
               addr := 4198400,
               size := 0,
               stmt := some (218, " *(.got)") },
             { name := ".got.plt",
               owner := "start.o",
               out := some ".got.plt",
               addr := 4198400,
               size := 0,
               stmt := some (224, " *(.got.plt)") },
             { name := ".igot.plt",
               owner := "start.o",
               out := some ".got.plt",
               addr := 4198400,
               size := 0,
               stmt := some (226, " *(.igot.plt)") },
             { name := ".data",
               owner := "start.o",
               out := some ".data",
               addr := 4198400,
               size := 0,
               stmt := some (230, " *(.data .data.* .gnu.linkonce.d.*)") },
             { name := ".data",
               owner := "u.o",
               out := some ".data",
               addr := 4198400,
               size := 0,
               stmt := some (230, " *(.data .data.* .gnu.linkonce.d.*)") },
             { name := ".bss",
               owner := "start.o",
               out := some ".bss",
               addr := 4198400,
               size := 0,
               stmt := some (243, " *(.bss .bss.* .gnu.linkonce.b.*)") },
             { name := ".bss",
               owner := "u.o",
               out := some ".bss",
               addr := 4198400,
               size := 0,
               stmt := some (243, " *(.bss .bss.* .gnu.linkonce.b.*)") },
             { name := ".note.vcc.unit",
               owner := "u.o",
               out := some ".note.vcc.unit",
               addr := 0,
               size := 112,
               stmt := none }],
    symRows := [{ row := 7, addr := 4194696, text := "_start" },
                { row := 7, addr := 4194701, text := "__vcc_env_ret" },
                { row := 7, addr := 4194710, text := "g" },
                { row := 8, addr := 4194711, text := "f" }],
    assigns := [{ addr := 4198400, target := "_edata" },
                { addr := 4198400, target := "__bss_start" },
                { addr := 4198400, target := "_end" }],
    allocs := [],
    loads := [],
    needed := [] }

/-- The unit's replayed object the driver read back (`CheckImage.commonInputs`). -/
def unitObjs : List ImageCommons.UnitObj :=
  [{ note := "vcc-unit-10\x00/handoff-commons/u.c\x00/handoff-commons/u.c\x00/\x00u\x00b8923a12a21145b7\x00\x000\x00\x000\x00O0\x00\x00\x00\x00\x00\x00\x00\x00\x000\x000\x00",
     secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
              { name := ".text", type := 1, flags := 6, size := 46, align := 1 },
              { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
              { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
              { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
              { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
              { name := ".note.vcc.unit", type := 7, flags := 0, size := 112, align := 4 },
              { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
              { name := ".eh_frame", type := 1, flags := 2, size := 56, align := 8 },
              { name := ".rela.eh_frame", type := 4, flags := 64, size := 24, align := 8 },
              { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
              { name := ".strtab", type := 3, flags := 0, size := 20, align := 1 },
              { name := ".shstrtab", type := 3, flags := 0, size := 114, align := 1 }],
     syms := [{ index := 2,
                name := "__vcc_text.Lvu",
                bind := 0,
                type := 0,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                size := 0 },
              { index := 3,
                name := "f",
                bind := 1,
                type := 2,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                size := 46 },
              { index := 4,
                name := "g",
                bind := 1,
                type := 0,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                size := 0 }] }]

/-! ## The position-independent executable (issue #1179) -/

/-- The PIE's bytes, in hex. -/
def pieImageHex : String :=
  "7f454c4602010100000000000000000003003e0001000000c1020000000000004000000000000000b813000000000000\
  000000004000380009004000110010000600000004000000400000000000000040000000000000004000000000000000\
  f801000000000000f8010000000000000800000000000000030000000400000038020000000000003802000000000000\
  38020000000000001c000000000000001c00000000000000010000000000000001000000050000000000000000000000\
  000000000000000000000000000000003403000000000000340300000000000000100000000000000100000006000000\
  200f000000000000201f000000000000201f000000000000e000000000000000e0000000000000000010000000000000\
  0200000006000000200f000000000000201f000000000000201f000000000000e000000000000000e000000000000000\
  080000000000000004000000040000005802000000000000580200000000000058020000000000003000000000000000\
  3000000000000000080000000000000053e5746404000000580200000000000058020000000000005802000000000000\
  30000000000000003000000000000000080000000000000051e574640600000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000100000000000000052e5746404000000200f000000000000\
  201f000000000000201f000000000000e000000000000000e00000000000000001000000000000002f6c696236342f6c\
  642d6c696e75782d7838362d36342e736f2e320000000000040000002000000005000000474e5500010001c004000000\
  0100000000000000020001c0040000000100000000000000010000000100000001000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000e80a00000031ffb83c0000000f05c3\
  4881ec88000000803c24004c8d1d0300000041ffe34c8d1d0300000041ffe331c0e8d9ffffff4881c488000000c30000\
  1400000000000000017a5200017810011b0c070890010000180000001c000000b0ffffff2e00000000470e90015f0a47\
  0e08410b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  0000000000000000000000000000000000000000000000000000000000000000f5feff6f000000008802000000000000\
  0500000000000000c0020000000000000600000000000000a8020000000000000a000000000000000100000000000000\
  0b000000000000001800000000000000150000000000000000000000000000001e000000000000000800000000000000\
  fbffff6f0000000001000008000000000000000000000000000000000000000000000000000000000000000000000000\
  000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  00000000000000000000000000000000040000006000000001000000564343007663632d756e69742d3130002f68616e\
  646f66662d636f6d6d6f6e732f752e63002f68616e646f66662d636f6d6d6f6e732f752e63002f007500623839323361\
  31326132313134356237000030000030004f300000000000000000003000300000000000000000000000000000000000\
  000000000000000000000000030001003802000000000000000000000000000000000000030002005802000000000000\
  00000000000000000000000003000300880200000000000000000000000000000000000003000400a802000000000000\
  00000000000000000000000003000500c00200000000000000000000000000000000000003000600c102000000000000\
  00000000000000000000000003000800000300000000000000000000000000000000000003000a00201f000000000000\
  00000000000000000000000003000b00002000000000000000000000000000000000000003000c000020000000000000\
  00000000000000000000000003000d0000000000000000000000000000000000010000000400f1ff0000000000000000\
  00000000000000000500000000000600d0020000000000000000000000000000000000000400f1ff0000000000000000\
  00000000000000001400000001000a00201f00000000000000000000000000001d00000012000600d002000000000000\
  2e000000000000001f00000012000600cf0200000000000001000000000000003400000012000600c102000000000000\
  0e000000000000002100000010000600c60200000000000000000000000000002f00000010000c000020000000000000\
  00000000000000003b00000010000b00002000000000000000000000000000004200000010000c000020000000000000\
  000000000000000000752e6f005f5f7663635f746578742e4c7675005f44594e414d494300660067005f5f7663635f65\
  6e765f726574005f5f6273735f7374617274005f6564617461005f656e640000c2020000000000000400000010000000\
  fcfffffffffffffff2020000000000000400000011000000fcffffffffffffff20030000000000000200000006000000\
  0f00000000000000002e73796d746162002e737472746162002e7368737472746162002e696e74657270002e6e6f7465\
  2e676e752e70726f7065727479002e676e752e68617368002e64796e73796d002e64796e737472002e72656c612e7465\
  7874002e72656c612e65685f6672616d65002e64796e616d6963002e64617461002e627373002e6e6f74652e7663632e\
  756e69740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
  0000000000000000000000000000000000000000000000001b0000000100000002000000000000003802000000000000\
  38020000000000001c000000000000000000000000000000010000000000000000000000000000002300000007000000\
  020000000000000058020000000000005802000000000000300000000000000000000000000000000800000000000000\
  000000000000000036000000f6ffff6f0200000000000000880200000000000088020000000000001c00000000000000\
  040000000000000008000000000000000000000000000000400000000b0000000200000000000000a802000000000000\
  a80200000000000018000000000000000500000001000000080000000000000018000000000000004800000003000000\
  0200000000000000c002000000000000c002000000000000010000000000000000000000000000000100000000000000\
  000000000000000055000000010000000600000000000000c102000000000000c1020000000000003d00000000000000\
  000000000000000001000000000000000000000000000000500000000400000040000000000000000000000000000000\
  e01200000000000030000000000000000e00000006000000080000000000000018000000000000006000000001000000\
  020000000000000000030000000000000003000000000000340000000000000000000000000000000800000000000000\
  00000000000000005b000000040000004000000000000000000000000000000010130000000000001800000000000000\
  0e00000008000000080000000000000018000000000000006a000000060000000300000000000000201f000000000000\
  200f000000000000e0000000000000000500000000000000080000000000000010000000000000007300000001000000\
  030000000000000000200000000000000010000000000000000000000000000000000000000000000100000000000000\
  000000000000000079000000080000000300000000000000002000000000000000100000000000000000000000000000\
  0000000000000000010000000000000000000000000000007e0000000700000000000000000000000000000000000000\
  001000000000000070000000000000000000000000000000040000000000000000000000000000000100000002000000\
  00000000000000000000000000000000701000000000000028020000000000000f000000100000000800000000000000\
  180000000000000009000000030000000000000000000000000000000000000098120000000000004700000000000000\
  000000000000000001000000000000000000000000000000110000000300000000000000000000000000000000000000\
  28130000000000008d00000000000000000000000000000001000000000000000000000000000000"

/-- The PIE. -/
def pieImageBytes : ByteArray := HandoffImage.ofHex pieImageHex

/-- The sha256 of `pieImageBytes`, as `regen.sh` recorded it. -/
def pieImageSha256 : String := "26d6e8cf85ca1bae0f64b6a3d6e28622f744092bffdb5761a0dea402fbe4f2f9"

/-- The file offset of the compiled `f`'s first byte in `pieImageBytes`. -/
def pieFOffset : Nat := 720

/-- The link address of the compiled `f`'s first byte in the PIE. -/
def pieFAddr : Nat := 720

/-- `objdump -d -z -w --insn-width=16` of the PIE, in the C locale. -/
def pieListing : String := "\nimage:     file format elf64-x86-64\n\n\nDisassembly of section .text:\n\n00000000000002c1 <_start>:\n 2c1:\te8 0a 00 00 00                                  \tcall   2d0 <f>\n\n00000000000002c6 <__vcc_env_ret>:\n 2c6:\t31 ff                                           \txor    %edi,%edi\n 2c8:\tb8 3c 00 00 00                                  \tmov    $0x3c,%eax\n 2cd:\t0f 05                                           \tsyscall\n\n00000000000002cf <g>:\n 2cf:\tc3                                              \tret\n\n00000000000002d0 <f>:\n 2d0:\t48 81 ec 88 00 00 00                            \tsub    $0x88,%rsp\n 2d7:\t80 3c 24 00                                     \tcmpb   $0x0,(%rsp)\n 2db:\t4c 8d 1d 03 00 00 00                            \tlea    0x3(%rip),%r11        # 2e5 <f+0x15>\n 2e2:\t41 ff e3                                        \tjmp    *%r11\n 2e5:\t4c 8d 1d 03 00 00 00                            \tlea    0x3(%rip),%r11        # 2ef <f+0x1f>\n 2ec:\t41 ff e3                                        \tjmp    *%r11\n 2ef:\t31 c0                                           \txor    %eax,%eax\n 2f1:\te8 d9 ff ff ff                                  \tcall   2cf <g>\n 2f6:\t48 81 c4 88 00 00 00                            \tadd    $0x88,%rsp\n 2fd:\tc3                                              \tret\n"

/-- The PIE link's map; its inputs are `startObjHex` and `unitObjHex`. -/
def pieMapText : String := "\nMerging program properties\n\nUpdated property 0xc0010002 (0x1) to merge start.o (0x1) and u.o (0x0)\n\nDiscarded input sections\n\n .note.GNU-stack\n                0x0000000000000000        0x0 start.o\n .note.GNU-stack\n                0x0000000000000000        0x0 u.o\n .note.gnu.property\n                0x0000000000000000       0x30 u.o\n\nMemory Configuration\n\nName             Origin             Length             Attributes\n*default*        0x0000000000000000 0xffffffffffffffff\n\nLinker script and memory map\n\nLOAD start.o\nLOAD u.o\n                [!provide]                        PROVIDE (__executable_start = SEGMENT_START (\"text-segment\", 0x0))\n                0x0000000000000238                . = (SEGMENT_START (\"text-segment\", 0x0) + SIZEOF_HEADERS)\n\n.interp         0x0000000000000238       0x1c\n *(.interp)\n .interp        0x0000000000000238       0x1c start.o\n\n.note.gnu.property\n                0x0000000000000258       0x30\n .note.gnu.property\n                0x0000000000000258       0x30 start.o\n\n.note.gnu.build-id\n *(.note.gnu.build-id)\n\n.hash\n *(.hash)\n\n.gnu.hash       0x0000000000000288       0x1c\n *(.gnu.hash)\n .gnu.hash      0x0000000000000288       0x1c start.o\n\n.dynsym         0x00000000000002a8       0x18\n *(.dynsym)\n .dynsym        0x00000000000002a8       0x18 start.o\n\n.dynstr         0x00000000000002c0        0x1\n *(.dynstr)\n .dynstr        0x00000000000002c0        0x1 start.o\n\n.gnu.version    0x00000000000002c2        0x0\n *(.gnu.version)\n .gnu.version   0x00000000000002c2        0x0 start.o\n\n.gnu.version_d  0x00000000000002c8        0x0\n *(.gnu.version_d)\n .gnu.version_d\n                0x00000000000002c8        0x0 start.o\n\n.gnu.version_r  0x00000000000002c8        0x0\n *(.gnu.version_r)\n .gnu.version_r\n                0x00000000000002c8        0x0 start.o\n\n.rela.dyn       0x00000000000002c8        0x0\n *(.rela.init)\n *(.rela.text .rela.text.* .rela.gnu.linkonce.t.*)\n *(.rela.fini)\n *(.rela.rodata .rela.rodata.* .rela.gnu.linkonce.r.*)\n *(.rela.data .rela.data.* .rela.gnu.linkonce.d.*)\n .rela.data.rel.ro\n                0x00000000000002c8        0x0 start.o\n *(.rela.tdata .rela.tdata.* .rela.gnu.linkonce.td.*)\n *(.rela.tbss .rela.tbss.* .rela.gnu.linkonce.tb.*)\n *(.rela.ctors)\n *(.rela.dtors)\n *(.rela.got)\n .rela.got      0x00000000000002c8        0x0 start.o\n *(.rela.bss .rela.bss.* .rela.gnu.linkonce.b.*)\n .rela.bss      0x00000000000002c8        0x0 start.o\n *(.rela.ldata .rela.ldata.* .rela.gnu.linkonce.l.*)\n *(.rela.lbss .rela.lbss.* .rela.gnu.linkonce.lb.*)\n *(.rela.lrodata .rela.lrodata.* .rela.gnu.linkonce.lr.*)\n *(.rela.ifunc)\n .rela.ifunc    0x00000000000002c8        0x0 start.o\n\n.rela.plt       0x00000000000002c8        0x0\n *(.rela.plt)\n .rela.plt      0x00000000000002c8        0x0 start.o\n *(.rela.iplt)\n\n.relr.dyn\n *(.relr.dyn)\n\n.init\n *(SORT_NONE(.init))\n\n.plt            0x00000000000002d0        0x0\n *(.plt)\n .plt           0x00000000000002d0        0x0 start.o\n *(.iplt)\n\n.plt.got        0x00000000000002c8        0x0\n *(.plt.got)\n .plt.got       0x00000000000002c8        0x0 start.o\n\n.plt.sec\n *(.plt.sec)\n\n.text           0x00000000000002c1       0x3d\n *(.text.unlikely .text.*_unlikely .text.unlikely.*)\n *(.text.exit .text.exit.*)\n *(.text.startup .text.startup.*)\n *(.text.hot .text.hot.*)\n *(SORT_BY_NAME(.text.sorted.*))\n *(.text .stub .text.* .gnu.linkonce.t.*)\n .text          0x00000000000002c1        0xf start.o\n                0x00000000000002c1                _start\n                0x00000000000002c6                __vcc_env_ret\n                0x00000000000002cf                g\n .text          0x00000000000002d0       0x2e u.o\n                0x00000000000002d0                f\n *(.gnu.warning)\n\n.fini\n *(SORT_NONE(.fini))\n                [!provide]                        PROVIDE (__etext = .)\n                [!provide]                        PROVIDE (_etext = .)\n                [!provide]                        PROVIDE (etext = .)\n\n.rodata\n *(.rodata .rodata.* .gnu.linkonce.r.*)\n\n.rodata1\n *(.rodata1)\n\n.eh_frame_hdr\n *(.eh_frame_hdr)\n *(.eh_frame_entry .eh_frame_entry.*)\n\n.eh_frame       0x0000000000000300       0x34\n *(.eh_frame)\n .eh_frame      0x0000000000000300        0x0 start.o\n .eh_frame      0x0000000000000300        0x0 start.o\n .eh_frame      0x0000000000000300       0x34 u.o\n                                         0x38 (size before relaxing)\n *(.eh_frame.*)\n\n.sframe         0x0000000000000334        0x0\n *(.sframe)\n .sframe        0x0000000000000334        0x0 start.o\n *(.sframe.*)\n\n.gcc_except_table\n *(.gcc_except_table .gcc_except_table.*)\n\n.gnu_extab\n *(.gnu_extab*)\n\n.exception_ranges\n *(.exception_ranges*)\n                0x0000000000001f20                . = DATA_SEGMENT_ALIGN (CONSTANT (MAXPAGESIZE), CONSTANT (COMMONPAGESIZE))\n\n.eh_frame\n *(.eh_frame)\n *(.eh_frame.*)\n\n.sframe\n *(.sframe)\n *(.sframe.*)\n\n.gnu_extab\n *(.gnu_extab)\n\n.gcc_except_table\n *(.gcc_except_table .gcc_except_table.*)\n\n.exception_ranges\n *(.exception_ranges*)\n\n.tdata          0x0000000000001f20        0x0\n                [!provide]                        PROVIDE (__tdata_start = .)\n *(.tdata .tdata.* .gnu.linkonce.td.*)\n\n.tbss\n *(.tbss .tbss.* .gnu.linkonce.tb.*)\n *(.tcommon)\n\n.preinit_array  0x0000000000001f20        0x0\n                [!provide]                        PROVIDE (__preinit_array_start = .)\n *(.preinit_array)\n                [!provide]                        PROVIDE (__preinit_array_end = .)\n\n.init_array     0x0000000000001f20        0x0\n                [!provide]                        PROVIDE (__init_array_start = .)\n *(SORT_BY_INIT_PRIORITY(.init_array.*) SORT_BY_INIT_PRIORITY(.ctors.*))\n *(.init_array EXCLUDE_FILE(*crtend?.o *crtend.o *crtbegin?.o *crtbegin.o) .ctors)\n                [!provide]                        PROVIDE (__init_array_end = .)\n\n.fini_array     0x0000000000001f20        0x0\n                [!provide]                        PROVIDE (__fini_array_start = .)\n *(SORT_BY_INIT_PRIORITY(.fini_array.*) SORT_BY_INIT_PRIORITY(.dtors.*))\n *(.fini_array EXCLUDE_FILE(*crtend?.o *crtend.o *crtbegin?.o *crtbegin.o) .dtors)\n                [!provide]                        PROVIDE (__fini_array_end = .)\n\n.ctors\n *crtbegin.o(.ctors)\n *crtbegin?.o(.ctors)\n *(EXCLUDE_FILE(*crtend?.o *crtend.o) .ctors)\n *(SORT_BY_NAME(.ctors.*))\n *(.ctors)\n\n.dtors\n *crtbegin.o(.dtors)\n *crtbegin?.o(.dtors)\n *(EXCLUDE_FILE(*crtend?.o *crtend.o) .dtors)\n *(SORT_BY_NAME(.dtors.*))\n *(.dtors)\n\n.jcr\n *(.jcr)\n\n.data.rel.ro    0x0000000000001f20        0x0\n *(.data.rel.ro.local* .gnu.linkonce.d.rel.ro.local.*)\n *(.data.rel.ro .data.rel.ro.* .gnu.linkonce.d.rel.ro.*)\n .data.rel.ro   0x0000000000001f20        0x0 start.o\n\n.dynamic        0x0000000000001f20       0xe0\n *(.dynamic)\n .dynamic       0x0000000000001f20       0xe0 start.o\n                0x0000000000001f20                _DYNAMIC\n\n.got            0x0000000000002000        0x0\n *(.got.plt)\n .got.plt       0x0000000000002000        0x0 start.o\n *(.igot.plt)\n *(.got)\n .got           0x0000000000002000        0x0 start.o\n *(.igot)\n                0x0000000000002000                . = DATA_SEGMENT_RELRO_END (., 0x0)\n\n.data           0x0000000000002000        0x0\n *(.data .data.* .gnu.linkonce.d.*)\n .data          0x0000000000002000        0x0 start.o\n .data          0x0000000000002000        0x0 u.o\n\n.data1\n *(.data1)\n                0x0000000000002000                _edata = .\n                [!provide]                        PROVIDE (edata = .)\n                0x0000000000002000                . = .\n                0x0000000000002000                __bss_start = .\n\n.bss            0x0000000000002000        0x0\n *(.dynbss)\n .dynbss        0x0000000000002000        0x0 start.o\n *(.bss .bss.* .gnu.linkonce.b.*)\n .bss           0x0000000000002000        0x0 start.o\n .bss           0x0000000000002000        0x0 u.o\n *(COMMON)\n                0x0000000000002000                . = ALIGN ((. != 0x0)?0x8:0x1)\n\n.lbss\n *(.dynlbss)\n *(.lbss .lbss.* .gnu.linkonce.lb.*)\n *(LARGE_COMMON)\n                0x0000000000002000                . = ALIGN (0x8)\n                0x0000000000002000                . = SEGMENT_START (\"ldata-segment\", .)\n\n.lrodata\n *(.lrodata .lrodata.* .gnu.linkonce.lr.*)\n\n.ldata          0x0000000000002000        0x0\n *(.ldata .ldata.* .gnu.linkonce.l.*)\n                0x0000000000002000                . = ALIGN ((. != 0x0)?0x8:0x1)\n                0x0000000000002000                . = ALIGN (0x8)\n                0x0000000000002000                _end = .\n                [!provide]                        PROVIDE (end = .)\n                0x0000000000002000                . = DATA_SEGMENT_END (.)\n\n.stab\n *(.stab)\n\n.stabstr\n *(.stabstr)\n\n.stab.excl\n *(.stab.excl)\n\n.stab.exclstr\n *(.stab.exclstr)\n\n.stab.index\n *(.stab.index)\n\n.stab.indexstr\n *(.stab.indexstr)\n\n.comment\n *(.comment)\n\n.note.vcc.unit  0x0000000000000000       0x70\n .note.vcc.unit\n                0x0000000000000000       0x70 u.o\n\n.gnu.build.attributes\n *(.gnu.build.attributes .gnu.build.attributes.*)\n\n.debug\n *(.debug)\n\n.line\n *(.line)\n\n.debug_srcinfo\n *(.debug_srcinfo)\n\n.debug_sfnames\n *(.debug_sfnames)\n\n.debug_aranges\n *(.debug_aranges)\n\n.debug_pubnames\n *(.debug_pubnames)\n\n.debug_info\n *(.debug_info .gnu.linkonce.wi.*)\n\n.debug_abbrev\n *(.debug_abbrev)\n\n.debug_line\n *(.debug_line .debug_line.* .debug_line_end)\n\n.debug_frame\n *(.debug_frame)\n\n.debug_str\n *(.debug_str)\n\n.debug_loc\n *(.debug_loc)\n\n.debug_macinfo\n *(.debug_macinfo)\n\n.debug_weaknames\n *(.debug_weaknames)\n\n.debug_funcnames\n *(.debug_funcnames)\n\n.debug_typenames\n *(.debug_typenames)\n\n.debug_varnames\n *(.debug_varnames)\n\n.debug_pubtypes\n *(.debug_pubtypes)\n\n.debug_ranges\n *(.debug_ranges)\n\n.debug_addr\n *(.debug_addr)\n\n.debug_line_str\n *(.debug_line_str)\n\n.debug_loclists\n *(.debug_loclists)\n\n.debug_macro\n *(.debug_macro)\n\n.debug_names\n *(.debug_names)\n\n.debug_rnglists\n *(.debug_rnglists)\n\n.debug_str_offsets\n *(.debug_str_offsets)\n\n.debug_sup\n *(.debug_sup)\n\n.gnu.attributes\n *(.gnu.attributes)\n\n/DISCARD/\n *(.note.GNU-stack)\n *(.gnu_debuglink)\n *(.gnu.lto_*)\nOUTPUT(image elf64-x86-64)\n"

/-- The input witness the driver collected for the PIE link. -/
def pieWitness : CommonEvidence.InputWitness :=
  { inputs := [{ occ := 0,
                 name := "start.o",
                 notes := [],
                 secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
                          { name := ".text", type := 1, flags := 6, size := 15, align := 1 },
                          { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
                          { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
                          { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
                          { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
                          { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
                          { name := ".strtab", type := 3, flags := 0, size := 26, align := 1 },
                          { name := ".shstrtab", type := 3, flags := 0, size := 84, align := 1 }],
                 syms := [{ index := 1,
                            name := "_start",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 14 },
                          { index := 2,
                            name := "f",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                            size := 0 },
                          { index := 3,
                            name := "__vcc_env_ret",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 5,
                            size := 0 },
                          { index := 4,
                            name := "g",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 14,
                            size := 1 }] },
               { occ := 1,
                 name := "u.o",
                 notes := ["vcc-unit-10\x00/handoff-commons/u.c\x00/handoff-commons/u.c\x00/\x00u\x00b8923a12a21145b7\x00\x000\x00\x000\x00O0\x00\x00\x00\x00\x00\x00\x00\x00\x000\x000\x00"],
                 secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
                          { name := ".text", type := 1, flags := 6, size := 46, align := 1 },
                          { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
                          { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
                          { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
                          { name := ".note.vcc.unit", type := 7, flags := 0, size := 112, align := 4 },
                          { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
                          { name := ".eh_frame", type := 1, flags := 2, size := 56, align := 8 },
                          { name := ".rela.eh_frame", type := 4, flags := 64, size := 24, align := 8 },
                          { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
                          { name := ".strtab", type := 3, flags := 0, size := 20, align := 1 },
                          { name := ".shstrtab", type := 3, flags := 0, size := 114, align := 1 }],
                 syms := [{ index := 2,
                            name := "__vcc_text.Lvu",
                            bind := 0,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 0 },
                          { index := 3,
                            name := "f",
                            bind := 1,
                            type := 2,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                            size := 46 },
                          { index := 4,
                            name := "g",
                            bind := 1,
                            type := 0,
                            vis := 0,
                            place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                            size := 0 }] }],
    rows := [{ name := ".note.GNU-stack", owner := "start.o", out := none, addr := 0, size := 0, stmt := none },
             { name := ".note.GNU-stack", owner := "u.o", out := none, addr := 0, size := 0, stmt := none },
             { name := ".note.gnu.property", owner := "u.o", out := none, addr := 0, size := 48, stmt := none },
             { name := ".interp",
               owner := "start.o",
               out := some ".interp",
               addr := 568,
               size := 28,
               stmt := some (27, " *(.interp)") },
             { name := ".note.gnu.property",
               owner := "start.o",
               out := some ".note.gnu.property",
               addr := 600,
               size := 48,
               stmt := none },
             { name := ".gnu.hash",
               owner := "start.o",
               out := some ".gnu.hash",
               addr := 648,
               size := 28,
               stmt := some (42, " *(.gnu.hash)") },
             { name := ".dynsym",
               owner := "start.o",
               out := some ".dynsym",
               addr := 680,
               size := 24,
               stmt := some (46, " *(.dynsym)") },
             { name := ".dynstr",
               owner := "start.o",
               out := some ".dynstr",
               addr := 704,
               size := 1,
               stmt := some (50, " *(.dynstr)") },
             { name := ".gnu.version",
               owner := "start.o",
               out := some ".gnu.version",
               addr := 706,
               size := 0,
               stmt := some (54, " *(.gnu.version)") },
             { name := ".gnu.version_d",
               owner := "start.o",
               out := some ".gnu.version_d",
               addr := 712,
               size := 0,
               stmt := some (58, " *(.gnu.version_d)") },
             { name := ".gnu.version_r",
               owner := "start.o",
               out := some ".gnu.version_r",
               addr := 712,
               size := 0,
               stmt := some (63, " *(.gnu.version_r)") },
             { name := ".rela.data.rel.ro",
               owner := "start.o",
               out := some ".rela.dyn",
               addr := 712,
               size := 0,
               stmt := some (72, " *(.rela.data .rela.data.* .rela.gnu.linkonce.d.*)") },
             { name := ".rela.got",
               owner := "start.o",
               out := some ".rela.dyn",
               addr := 712,
               size := 0,
               stmt := some (79, " *(.rela.got)") },
             { name := ".rela.bss",
               owner := "start.o",
               out := some ".rela.dyn",
               addr := 712,
               size := 0,
               stmt := some (81, " *(.rela.bss .rela.bss.* .rela.gnu.linkonce.b.*)") },
             { name := ".rela.ifunc",
               owner := "start.o",
               out := some ".rela.dyn",
               addr := 712,
               size := 0,
               stmt := some (86, " *(.rela.ifunc)") },
             { name := ".rela.plt",
               owner := "start.o",
               out := some ".rela.plt",
               addr := 712,
               size := 0,
               stmt := some (90, " *(.rela.plt)") },
             { name := ".plt",
               owner := "start.o",
               out := some ".plt",
               addr := 720,
               size := 0,
               stmt := some (101, " *(.plt)") },
             { name := ".plt.got",
               owner := "start.o",
               out := some ".plt.got",
               addr := 712,
               size := 0,
               stmt := some (106, " *(.plt.got)") },
             { name := ".text",
               owner := "start.o",
               out := some ".text",
               addr := 705,
               size := 15,
               stmt := some (118, " *(.text .stub .text.* .gnu.linkonce.t.*)") },
             { name := ".text",
               owner := "u.o",
               out := some ".text",
               addr := 720,
               size := 46,
               stmt := some (118, " *(.text .stub .text.* .gnu.linkonce.t.*)") },
             { name := ".eh_frame",
               owner := "start.o",
               out := some ".eh_frame",
               addr := 768,
               size := 0,
               stmt := some (144, " *(.eh_frame)") },
             { name := ".eh_frame",
               owner := "start.o",
               out := some ".eh_frame",
               addr := 768,
               size := 0,
               stmt := some (144, " *(.eh_frame)") },
             { name := ".eh_frame",
               owner := "u.o",
               out := some ".eh_frame",
               addr := 768,
               size := 52,
               stmt := some (144, " *(.eh_frame)") },
             { name := ".sframe",
               owner := "start.o",
               out := some ".sframe",
               addr := 820,
               size := 0,
               stmt := some (152, " *(.sframe)") },
             { name := ".data.rel.ro",
               owner := "start.o",
               out := some ".data.rel.ro",
               addr := 7968,
               size := 0,
               stmt := some (227, " *(.data.rel.ro .data.rel.ro.* .gnu.linkonce.d.rel.ro.*)") },
             { name := ".dynamic",
               owner := "start.o",
               out := some ".dynamic",
               addr := 7968,
               size := 224,
               stmt := some (231, " *(.dynamic)") },
             { name := ".got.plt",
               owner := "start.o",
               out := some ".got",
               addr := 8192,
               size := 0,
               stmt := some (236, " *(.got.plt)") },
             { name := ".got",
               owner := "start.o",
               out := some ".got",
               addr := 8192,
               size := 0,
               stmt := some (239, " *(.got)") },
             { name := ".data",
               owner := "start.o",
               out := some ".data",
               addr := 8192,
               size := 0,
               stmt := some (245, " *(.data .data.* .gnu.linkonce.d.*)") },
             { name := ".data",
               owner := "u.o",
               out := some ".data",
               addr := 8192,
               size := 0,
               stmt := some (245, " *(.data .data.* .gnu.linkonce.d.*)") },
             { name := ".dynbss",
               owner := "start.o",
               out := some ".bss",
               addr := 8192,
               size := 0,
               stmt := some (257, " *(.dynbss)") },
             { name := ".bss",
               owner := "start.o",
               out := some ".bss",
               addr := 8192,
               size := 0,
               stmt := some (259, " *(.bss .bss.* .gnu.linkonce.b.*)") },
             { name := ".bss",
               owner := "u.o",
               out := some ".bss",
               addr := 8192,
               size := 0,
               stmt := some (259, " *(.bss .bss.* .gnu.linkonce.b.*)") },
             { name := ".note.vcc.unit",
               owner := "u.o",
               out := some ".note.vcc.unit",
               addr := 0,
               size := 112,
               stmt := none }],
    symRows := [{ row := 18, addr := 705, text := "_start" },
                { row := 18, addr := 710, text := "__vcc_env_ret" },
                { row := 18, addr := 719, text := "g" },
                { row := 19, addr := 720, text := "f" },
                { row := 25, addr := 7968, text := "_DYNAMIC" }],
    assigns := [{ addr := 8192, target := "_edata" },
                { addr := 8192, target := "__bss_start" },
                { addr := 8192, target := "_end" }],
    allocs := [],
    loads := [],
    needed := [] }

/-- The unit's replayed object the driver read back for the PIE link. -/
def pieUnitObjs : List ImageCommons.UnitObj :=
  [{ note := "vcc-unit-10\x00/handoff-commons/u.c\x00/handoff-commons/u.c\x00/\x00u\x00b8923a12a21145b7\x00\x000\x00\x000\x00O0\x00\x00\x00\x00\x00\x00\x00\x00\x000\x000\x00",
     secs := [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
              { name := ".text", type := 1, flags := 6, size := 46, align := 1 },
              { name := ".rela.text", type := 4, flags := 64, size := 24, align := 8 },
              { name := ".data", type := 1, flags := 3, size := 0, align := 1 },
              { name := ".bss", type := 8, flags := 3, size := 0, align := 1 },
              { name := ".note.GNU-stack", type := 1, flags := 0, size := 0, align := 1 },
              { name := ".note.vcc.unit", type := 7, flags := 0, size := 112, align := 4 },
              { name := ".note.gnu.property", type := 7, flags := 2, size := 48, align := 8 },
              { name := ".eh_frame", type := 1, flags := 2, size := 56, align := 8 },
              { name := ".rela.eh_frame", type := 4, flags := 64, size := 24, align := 8 },
              { name := ".symtab", type := 2, flags := 0, size := 120, align := 8 },
              { name := ".strtab", type := 3, flags := 0, size := 20, align := 1 },
              { name := ".shstrtab", type := 3, flags := 0, size := 114, align := 1 }],
     syms := [{ index := 2,
                name := "__vcc_text.Lvu",
                bind := 0,
                type := 0,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                size := 0 },
              { index := 3,
                name := "f",
                bind := 1,
                type := 2,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.section 1 0,
                size := 46 },
              { index := 4,
                name := "g",
                bind := 1,
                type := 0,
                vis := 0,
                place := VerifiedCC.Target.CommonEvidence.InputPlace.undef,
                size := 0 }] }]

end VerifiedCC.HandoffCommonsImage
