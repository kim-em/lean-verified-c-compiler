"""Corrupt one thing in a linked ELF64 executable (tests of the linked-image check).

usage: corrupt.py IN OUT KIND ARG...
  code SYM OFF      flip the bits of the byte at SYM + OFF
  symval SYM DELTA  add DELTA to the value of the symbol SYM
  segw SECTION      make the loadable segment holding SECTION writable (PF_W)
  secw SECTION      set SHF_WRITE on SECTION
  overlap A B       move the segment holding section B onto the last page of
                    the segment holding section A
  truncate N        keep the first N bytes
  entry SYM         set the entry point e_entry to the value of SYM
  symtype SYM T     set the ELF type of the symbol SYM to T
  symshndx SYM N    set the section index of the symbol SYM to N
  segflags SECTION F  set the flags of the loadable segment holding SECTION to F
  segvaddr SECTION D  add D to p_vaddr of the loadable segment holding SECTION
  segalign SECTION A  set p_align of the loadable segment holding SECTION to A
  relinfo RELA SECTION  make the relocation section RELA apply to SECTION (sh_info)
  segmemsz SECTION D  add D to p_memsz of the loadable segment holding SECTION
  secname A B       give section A the name of section B (sh_name)
  symsec SYM SECTION  set the section index of the symbol SYM to SECTION's
  phnum N           move the program-header table to the end of the file,
                    padded with PT_NULL entries to N entries
  stackload VADDR MEMSZ FLAGS  turn PT_GNU_STACK into a PT_LOAD with no file
                    contents at VADDR, MEMSZ bytes, with FLAGS, placed among
                    the PT_LOAD headers in p_vaddr order
  segoffset SECTION OFF  set p_offset of the loadable segment holding SECTION
  reltype RELA I T  set the type of relocation I of the relocation section RELA
  allocdup A B      make section A allocated, with B's address, offset and size
  xnum              set e_phnum to PN_XNUM (0xffff), the real count in section 0's sh_info
  reldup A B        give the relocation section A the file range (sh_offset, sh_size) of B
  secbyte SECTION OFF  flip the bits of the byte at offset OFF of SECTION's contents
  slotbyte RELA I   flip the bits of the low byte of the field of relocation I of RELA
                    (a GOT slot, for a dynamic relocation)
  reloff RELA I D   add D to r_offset of relocation I of RELA
  relat RELA I SYM  set r_offset of relocation I of RELA to the value of the symbol SYM
  dyntag TAG V      set the value of every dynamic-section entry with tag TAG to V
  retag TAG NEW     set the tag of every dynamic-section entry with tag TAG to NEW
                    (both: the entries before the first DT_NULL)
  relro D           add D to p_memsz of PT_GNU_RELRO
  phdrvaddr D       add D to p_vaddr of PT_PHDR
  secunalloc SECTION  clear SHF_ALLOC on SECTION (its address is kept)
  dynadd TAG V      turn the first DT_NULL entry of the dynamic section into (TAG, V),
                    keeping a DT_NULL after it
  dynpad TAG V      turn the second-to-last entry of the dynamic section, a DT_NULL
                    after the first and before another, into (TAG, V): past the terminator
  dynpadis TAG V    fail unless the second-to-last entry of the dynamic section is (TAG, V),
                    after a DT_NULL and before a last DT_NULL (DST is an unchanged copy)
  dynend TAG SECTION  set the value of every dynamic-section entry with tag TAG to the
                    end address of SECTION (sh_addr + sh_size), before the first DT_NULL
  interpvaddr D     add D to p_vaddr of PT_INTERP
  hashloop          in .hash, make the chain of the first nonempty bucket's symbol y
                    point back to y (a cycle reachable from a bucket)
  relroentry        set PT_GNU_RELRO to the page holding e_entry (p_vaddr, p_memsz 0x1000)
  relrodup          turn PT_GNU_STACK into a copy of PT_GNU_RELRO (a second header)
  reladdat RELA SYM D  add D to r_addend of the relocation of RELA whose r_offset is SYM's value
  relmove RELA SYM SYM2  set r_offset of the relocation of RELA at SYM's value to SYM2's value
  relaaddend RELA SECTION SYM  set r_addend of the relocation of RELA whose r_offset is
                    SECTION's address to the value of SYM (.symtab)
  phdrnull          set the type of PT_PHDR to PT_NULL
  phdrswap          swap the first two program headers (PT_PHDR, then the next one)
  symword SYM V     set the 8 bytes in the file at SYM's value (in its section) to V
  symwordis SYM V   fail unless those 8 bytes are V (DST is an unchanged copy)
  gnuhashmiss SYM   in .gnu.hash, flip bit 1 of the chain hash of the dynamic symbol
                    SYM (its chain-end bit kept), so that a lookup of SYM misses
  tls FIELD D       add D to FIELD (offset, vaddr, filesz, memsz or align) of PT_TLS
  tlsat SECTION     set PT_TLS's p_offset, p_vaddr (and p_paddr) and p_filesz to SECTION's, and
                    p_memsz to its p_filesz plus the old tail
  tlsdup            turn PT_GNU_STACK into a copy of PT_TLS (a second PT_TLS)
  dynbind SYM B     set the binding of the dynamic symbol SYM (.dynsym) to B
  dynother SYM V    set st_other (the visibility) of the dynamic symbol SYM to V
"""
import struct
import sys


def sections(b):
    shoff, = struct.unpack_from("<Q", b, 40)
    shnum, shstrndx = struct.unpack_from("<HH", b, 60)
    hdrs = []
    for i in range(shnum):
        o = shoff + 64 * i
        name, typ, flags, addr, off, size, link = struct.unpack_from("<IIQQQQI", b, o)
        hdrs.append(dict(o=o, name=name, type=typ, flags=flags, addr=addr, off=off, size=size, link=link))
    st = hdrs[shstrndx]
    for h in hdrs:
        n = st["off"] + h["name"]
        h["name"] = b[n:b.index(b"\0", n)].decode()
    return hdrs


def section(b, name):
    return next(h for h in sections(b) if h["name"] == name)


def section_index(b, name):
    return next(i for i, h in enumerate(sections(b)) if h["name"] == name)


def symbol(b, name, table=2):
    ss = sections(b)
    symtab = next(h for h in ss if h["type"] == table)
    strtab = ss[symtab["link"]]
    for i in range(symtab["size"] // 24):
        o = symtab["off"] + 24 * i
        n, = struct.unpack_from("<I", b, o)
        n += strtab["off"]
        if b[n:b.index(b"\0", n)].decode() == name:
            return o
    raise SystemExit(f"no symbol {name}")


def segment_of(b, addr):
    phoff, = struct.unpack_from("<Q", b, 32)
    phnum, = struct.unpack_from("<H", b, 56)
    for i in range(phnum):
        o = phoff + 56 * i
        typ, flags, off, vaddr, paddr, filesz, memsz = struct.unpack_from("<IIQQQQQ", b, o)
        if typ == 1 and vaddr <= addr < vaddr + memsz:
            return o, flags, off, vaddr, memsz
    raise SystemExit(f"no segment at {addr:#x}")


def main():
    src, dst, kind, *args = sys.argv[1:]
    b = bytearray(open(src, "rb").read())
    if kind == "code":
        o = symbol(b, args[0])
        value, = struct.unpack_from("<Q", b, o + 8)
        addr = value + int(args[1], 0)
        h = next(h for h in sections(b) if h["addr"] <= addr < h["addr"] + h["size"] and h["type"] != 8)
        b[h["off"] + addr - h["addr"]] ^= 0xFF
    elif kind == "symval":
        o = symbol(b, args[0])
        value, = struct.unpack_from("<Q", b, o + 8)
        struct.pack_into("<Q", b, o + 8, value + int(args[1], 0))
    elif kind == "segw":
        o, flags, *_ = segment_of(b, section(b, args[0])["addr"])
        struct.pack_into("<I", b, o + 4, flags | 2)
    elif kind == "secw":
        h = section(b, args[0])
        struct.pack_into("<Q", b, h["o"] + 8, h["flags"] | 1)
    elif kind == "overlap":
        _, _, _, va, ma = segment_of(b, section(b, args[0])["addr"])
        o, _, off, vb, _ = segment_of(b, section(b, args[1])["addr"])
        last = (va + ma - 1) // 4096 * 4096
        new = last + off % 4096
        struct.pack_into("<QQ", b, o + 16, new, new)
    elif kind == "truncate":
        del b[int(args[0]):]
    elif kind == "entry":
        o = symbol(b, args[0])
        value, = struct.unpack_from("<Q", b, o + 8)
        struct.pack_into("<Q", b, 24, value)
    elif kind == "symtype":
        o = symbol(b, args[0])
        b[o + 4] = (b[o + 4] & 0xF0) | int(args[1], 0)
    elif kind == "dynbind":
        o = symbol(b, args[0], 11)
        b[o + 4] = (b[o + 4] & 0x0F) | (int(args[1], 0) << 4)
    elif kind == "dynother":
        o = symbol(b, args[0], 11)
        b[o + 5] = int(args[1], 0)
    elif kind == "symshndx":
        o = symbol(b, args[0])
        struct.pack_into("<H", b, o + 6, int(args[1], 0))
    elif kind == "segflags":
        o, *_ = segment_of(b, section(b, args[0])["addr"])
        struct.pack_into("<I", b, o + 4, int(args[1], 0))
    elif kind == "segvaddr":
        o, _, _, vaddr, _ = segment_of(b, section(b, args[0])["addr"])
        struct.pack_into("<QQ", b, o + 16, vaddr + int(args[1], 0), vaddr + int(args[1], 0))
    elif kind == "segalign":
        o, *_ = segment_of(b, section(b, args[0])["addr"])
        struct.pack_into("<Q", b, o + 48, int(args[1], 0))
    elif kind == "segmemsz":
        o, *_ = segment_of(b, section(b, args[0])["addr"])
        memsz, = struct.unpack_from("<Q", b, o + 40)
        struct.pack_into("<Q", b, o + 40, memsz + int(args[1], 0))
    elif kind == "secname":
        o = section(b, args[0])["o"]
        shoff, = struct.unpack_from("<Q", b, 40)
        name, = struct.unpack_from("<I", b, shoff + 64 * section_index(b, args[1]))
        struct.pack_into("<I", b, o, name)
    elif kind == "symsec":
        o = symbol(b, args[0])
        struct.pack_into("<H", b, o + 6, section_index(b, args[1]))
    elif kind == "relinfo":
        h = section(b, args[0])
        struct.pack_into("<I", b, h["o"] + 44, section_index(b, args[1]))
    elif kind == "phnum":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        table = bytes(b[phoff:phoff + 56 * phnum]) + bytes(56 * (int(args[0], 0) - phnum))
        while len(b) % 8:
            b.append(0)
        struct.pack_into("<Q", b, 32, len(b))
        struct.pack_into("<H", b, 56, int(args[0], 0))
        b += table
    elif kind == "stackload":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        o = next(phoff + 56 * i for i in range(phnum)
                 if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 0x6474E551)
        vaddr, memsz, flags = (int(a, 0) for a in args)
        struct.pack_into("<IIQQQQQQ", b, o, 1, flags, vaddr % 4096, vaddr, vaddr, 0, memsz, 0x1000)
        # Moved before the first PT_LOAD above it, so the PT_LOAD headers
        # still ascend by p_vaddr, as the reader requires (#169's sixth
        # review) and ld writes them.
        hs = [bytes(b[phoff + 56 * i:phoff + 56 * (i + 1)]) for i in range(phnum)]
        new = hs.pop((o - phoff) // 56)
        at = next((i for i, h in enumerate(hs)
                   if struct.unpack_from("<I", h)[0] == 1 and struct.unpack_from("<Q", h, 16)[0] > vaddr), len(hs))
        hs.insert(at, new)
        b[phoff:phoff + 56 * phnum] = b"".join(hs)
    elif kind == "segoffset":
        o, *_ = segment_of(b, section(b, args[0])["addr"])
        struct.pack_into("<Q", b, o + 8, int(args[1], 0))
    elif kind == "reltype":
        h = section(b, args[0])
        o = h["off"] + 24 * int(args[1], 0) + 8
        info, = struct.unpack_from("<Q", b, o)
        struct.pack_into("<Q", b, o, info // 2 ** 32 * 2 ** 32 + int(args[2], 0))
    elif kind == "allocdup":
        a, t = section(b, args[0]), section(b, args[1])
        struct.pack_into("<QQQQ", b, a["o"] + 8, a["flags"] | 2, t["addr"], t["off"], t["size"])
    elif kind == "xnum":
        phnum, = struct.unpack_from("<H", b, 56)
        shoff, = struct.unpack_from("<Q", b, 40)
        struct.pack_into("<H", b, 56, 0xFFFF)
        struct.pack_into("<I", b, shoff + 44, phnum)
    elif kind == "reldup":
        a, t = section(b, args[0]), section(b, args[1])
        struct.pack_into("<QQ", b, a["o"] + 24, t["off"], t["size"])
    elif kind in ("symword", "symwordis"):
        so = symbol(b, args[0])
        addr, = struct.unpack_from("<Q", b, so + 8)
        shndx, = struct.unpack_from("<H", b, so + 6)
        ss = sections(b)
        if not 0 < shndx < len(ss):
            raise SystemExit(f"{args[0]} is not defined in a section")
        t = ss[shndx]
        if not (t["addr"] <= addr and addr + 8 <= t["addr"] + t["size"] and t["type"] != 8 and t["flags"] & 2):
            raise SystemExit(f"{args[0]}'s word is not in its section's file contents")
        if kind == "symword":
            struct.pack_into("<Q", b, t["off"] + addr - t["addr"], int(args[1], 0))
        elif struct.unpack_from("<Q", b, t["off"] + addr - t["addr"])[0] != int(args[1], 0):
            raise SystemExit(f"the word at {args[0]} is not {args[1]}")
    elif kind == "secbyte":
        h = section(b, args[0])
        b[h["off"] + int(args[1], 0)] ^= 0xFF
    elif kind == "slotbyte":
        h = section(b, args[0])
        addr, = struct.unpack_from("<Q", b, h["off"] + 24 * int(args[1], 0))
        t = next(t for t in sections(b) if t["addr"] <= addr < t["addr"] + t["size"] and t["type"] != 8
                 and t["flags"] & 2)
        b[t["off"] + addr - t["addr"]] ^= 0xFF
    elif kind == "reloff":
        h = section(b, args[0])
        o = h["off"] + 24 * int(args[1], 0)
        off, = struct.unpack_from("<Q", b, o)
        struct.pack_into("<Q", b, o, off + int(args[2], 0))
    elif kind == "relat":
        h = section(b, args[0])
        value, = struct.unpack_from("<Q", b, symbol(b, args[2]) + 8)
        struct.pack_into("<Q", b, h["off"] + 24 * int(args[1], 0), value)
    elif kind in ("dyntag", "retag"):
        h = next(h for h in sections(b) if h["type"] == 6)
        n = 0
        for i in range(h["size"] // 16):
            t, = struct.unpack_from("<Q", b, h["off"] + 16 * i)
            if t == 0:
                break
            if t == int(args[0], 0):
                struct.pack_into("<Q", b, h["off"] + 16 * i + (8 if kind == "dyntag" else 0), int(args[1], 0))
                n += 1
        if n == 0:
            raise SystemExit(f"no dynamic tag {args[0]}")
    elif kind in ("tls", "tlsat", "tlsdup"):
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        types = [struct.unpack_from("<I", b, phoff + 56 * i)[0] for i in range(phnum)]
        o = phoff + 56 * types.index(7)
        if kind == "tls":
            at = dict(offset=8, vaddr=16, filesz=32, memsz=40, align=48)[args[0]]
            v, = struct.unpack_from("<Q", b, o + at)
            struct.pack_into("<Q", b, o + at, v + int(args[1], 0))
        elif kind == "tlsat":
            h = section(b, args[0])
            filesz, memsz = struct.unpack_from("<QQ", b, o + 32)
            struct.pack_into("<QQQ", b, o + 8, h["off"], h["addr"], h["addr"])
            struct.pack_into("<QQ", b, o + 32, h["size"], h["size"] + memsz - filesz)
        else:
            d = phoff + 56 * types.index(0x6474E551)
            b[d:d + 56] = b[o:o + 56]
    elif kind == "relro":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        o = next(phoff + 56 * i for i in range(phnum)
                 if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 0x6474E552)
        memsz, = struct.unpack_from("<Q", b, o + 40)
        struct.pack_into("<Q", b, o + 40, memsz + int(args[0], 0))
    elif kind == "relrodup":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        offs = [phoff + 56 * i for i in range(phnum)]
        r = next(o for o in offs if struct.unpack_from("<I", b, o)[0] == 0x6474E552)
        g = next(o for o in offs if struct.unpack_from("<I", b, o)[0] == 0x6474E551)
        b[g:g + 56] = b[r:r + 56]
    elif kind == "phdrvaddr":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        o = next(phoff + 56 * i for i in range(phnum) if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 6)
        vaddr, = struct.unpack_from("<Q", b, o + 16)
        struct.pack_into("<Q", b, o + 16, vaddr + int(args[0], 0))
    elif kind == "secunalloc":
        h = section(b, args[0])
        struct.pack_into("<Q", b, h["o"] + 8, h["flags"] & ~2)
    elif kind == "dynadd":
        h = next(h for h in sections(b) if h["type"] == 6)
        tags = [struct.unpack_from("<Q", b, h["off"] + 16 * i)[0] for i in range(h["size"] // 16)]
        i = tags.index(0)
        if 0 not in tags[i + 1:]:
            raise SystemExit("no spare DT_NULL entry")
        struct.pack_into("<QQ", b, h["off"] + 16 * i, int(args[0], 0), int(args[1], 0))
    elif kind == "dynpad":
        h = next(h for h in sections(b) if h["type"] == 6)
        tags = [struct.unpack_from("<Q", b, h["off"] + 16 * i)[0] for i in range(h["size"] // 16)]
        if 0 not in tags:
            raise SystemExit("no DT_NULL entry")
        if len(tags) < 3 or tags.index(0) >= len(tags) - 2 or tags[-1] != 0 or tags[-2] != 0:
            raise SystemExit("no two DT_NULL entries after the terminator")
        struct.pack_into("<QQ", b, h["off"] + 16 * (len(tags) - 2), int(args[0], 0), int(args[1], 0))
    elif kind == "dynpadis":
        h = next(h for h in sections(b) if h["type"] == 6)
        ents = [struct.unpack_from("<QQ", b, h["off"] + 16 * i) for i in range(h["size"] // 16)]
        tags = [t for t, _ in ents]
        if not (len(ents) >= 3 and 0 in tags and tags.index(0) < len(ents) - 2 and tags[-1] == 0
                and ents[-2] == (int(args[0], 0), int(args[1], 0))):
            raise SystemExit(f"the entry before the last DT_NULL is not ({args[0]}, {args[1]}) past the terminator")
    elif kind == "dynend":
        e = section(b, args[1])
        h = next(h for h in sections(b) if h["type"] == 6)
        n = 0
        for i in range(h["size"] // 16):
            t, = struct.unpack_from("<Q", b, h["off"] + 16 * i)
            if t == 0:
                break
            if t == int(args[0], 0):
                struct.pack_into("<Q", b, h["off"] + 16 * i + 8, e["addr"] + e["size"])
                n += 1
        if n == 0:
            raise SystemExit(f"no dynamic tag {args[0]}")
    elif kind == "interpvaddr":
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        o = next(phoff + 56 * i for i in range(phnum) if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 3)
        vaddr, = struct.unpack_from("<Q", b, o + 16)
        struct.pack_into("<Q", b, o + 16, vaddr + int(args[0], 0))
    elif kind == "hashloop":
        h = section(b, ".hash")
        nb, nc = struct.unpack_from("<II", b, h["off"])
        y = next(v for v in struct.unpack_from(f"<{nb}I", b, h["off"] + 8) if v != 0)
        struct.pack_into("<I", b, h["off"] + 8 + 4 * (nb + y), y)
    elif kind in ("reladdat", "relmove"):
        h = section(b, args[0])
        value, = struct.unpack_from("<Q", b, symbol(b, args[1]) + 8)
        o = next((h["off"] + 24 * i for i in range(h["size"] // 24)
                  if struct.unpack_from("<Q", b, h["off"] + 24 * i)[0] == value), None)
        if o is None:
            raise SystemExit(f"no relocation of {args[0]} at {args[1]}")
        if kind == "reladdat":
            addend, = struct.unpack_from("<q", b, o + 16)
            struct.pack_into("<q", b, o + 16, addend + int(args[2], 0))
        else:
            to, = struct.unpack_from("<Q", b, symbol(b, args[2]) + 8)
            struct.pack_into("<Q", b, o, to)
    elif kind == "relaaddend":
        h = section(b, args[0])
        at = section(b, args[1])["addr"]
        value, = struct.unpack_from("<Q", b, symbol(b, args[2]) + 8)
        o = next((h["off"] + 24 * i for i in range(h["size"] // 24)
                  if struct.unpack_from("<Q", b, h["off"] + 24 * i)[0] == at), None)
        if o is None:
            raise SystemExit(f"no relocation of {args[0]} at {args[1]}")
        struct.pack_into("<Q", b, o + 16, value)
    elif kind in ("phdrnull", "phdrswap"):
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        i = next(i for i in range(phnum) if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 6)
        if kind == "phdrnull":
            struct.pack_into("<I", b, phoff + 56 * i, 0)
        else:
            if i != 0:
                raise SystemExit("PT_PHDR is not the first program header")
            first, second = bytes(b[phoff:phoff + 56]), bytes(b[phoff + 56:phoff + 112])
            b[phoff:phoff + 56], b[phoff + 56:phoff + 112] = second, first
    elif kind == "gnuhashmiss":
        ss = sections(b)
        dynsym = next(h for h in ss if h["type"] == 11)
        dynstr = ss[dynsym["link"]]
        def dname(i):
            n = dynstr["off"] + struct.unpack_from("<I", b, dynsym["off"] + 24 * i)[0]
            return b[n:b.index(b"\0", n)].decode()
        i = next((i for i in range(dynsym["size"] // 24) if dname(i) == args[0]), None)
        if i is None:
            raise SystemExit(f"no dynamic symbol {args[0]}")
        h = section(b, ".gnu.hash")
        nb, symoffset, bloom = struct.unpack_from("<III", b, h["off"])
        if i < symoffset:
            raise SystemExit(f"{args[0]} is not in .gnu.hash's chains")
        o = h["off"] + 16 + 8 * bloom + 4 * nb + 4 * (i - symoffset)
        v, = struct.unpack_from("<I", b, o)
        struct.pack_into("<I", b, o, v ^ 2)
    elif kind == "relroentry":
        entry, = struct.unpack_from("<Q", b, 24)
        phoff, = struct.unpack_from("<Q", b, 32)
        phnum, = struct.unpack_from("<H", b, 56)
        o = next(phoff + 56 * i for i in range(phnum)
                 if struct.unpack_from("<I", b, phoff + 56 * i)[0] == 0x6474E552)
        struct.pack_into("<Q", b, o + 16, entry // 4096 * 4096)
        struct.pack_into("<Q", b, o + 40, 0x1000)
    else:
        raise SystemExit(f"unknown corruption {kind}")
    open(dst, "wb").write(b)


main()
