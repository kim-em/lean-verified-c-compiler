"""Unit tests of scripts/musl_shared_inventory.py (docs/design/MUSL-SHARED.md,
MUSL-SH-2; run by tests/run.sh, area scripts), on a stand-in musl tree that
the host gcc compiles as musl does (`-fPIC -ffunction-sections
-fdata-sections`) and links as musl links `libc.so` (`-shared -nostdlib
--dynamic-list`, with a link map and `libgcc.a`), so the tests need no musl
build.

Checked on the stock shape, which passes: the loader's store to the listed
object `__environ` and a reached helper's read of it are data slots, and
`__environ` is a defined `STT_OBJECT`; the closure follows a static
function, a hidden callee and the loader's own functions; a listed function
that only unreached code calls is not in it (the control); the link map
selects the objects (a stale object under `obj/` is not counted) and the
`libgcc.a` member, in both of GNU ld's record layouts; the image report has
the entry, program header fields, dynamic entry values and only the
dynamic tables' relocations (the image is also linked with
`--emit-relocs`).

Checked to fail, naming the function: a reached helper's call of the listed
`malloc`, with the walk continuing into `malloc`'s body to its call of the
listed `free`; the loader's own call of `malloc`; `malloc`'s address in a
retained pointer table that reached code reads; `malloc`'s address in the
initialiser of a listed object that the loader calls through; and a hidden
assembly label without `.type` that jumps to `malloc`. A comment in the
dynamic list names nothing, and a non-C locale changes no verdict. Usage
and input errors exit 2: a tree without the loader, an option without its
value, a missing image, a relocatable object given as the image, and no
image without `--no-libc`.

Prints one PASS/FAIL line per test, then "musl-shared-inventory-test: N
results"; exits 1 if any fails. Scratch goes to $TMPDIR, else /var/tmp.
Usage: python3 -I tests/musl_shared_inventory_test.py"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "scripts", "musl_shared_inventory.py")

fails = 0
count = 0


def check(name, ok, why=""):
    global fails, count
    count += 1
    print(("PASS " if ok else "FAIL ") + "musl-shared-inventory-test: " + name + ("" if ok else f" ({str(why)[:2000]})"))
    if not ok:
        fails += 1


work = tempfile.mkdtemp(prefix="vcc-musl-shared-inventory-test-", dir=os.environ.get("TMPDIR") or "/var/tmp")

DLIST = "{\n__environ;\nmalloc;\nfree;\n};\n"

# The loader stores to `__environ` and calls `helper`; `helper` reads
# `__environ` (getenv's shape) through the static `inner` and calls the hidden
# `__libc_malloc`; `cmul` needs libgcc's `__muldc3`; `unreached` calls
# `malloc`, but nothing reached calls `unreached`.
HID = '__attribute__((visibility("hidden")))'
STOCK = {
    "ldso/dynlink.c": "extern char **__environ; int helper(void); "
                      "int __dls3(void) { __environ = 0; return helper(); }",
    "ldso/dlstart.c": "int __dls3(void); int _dlstart_c(void) { return __dls3(); }",
    "src/env/__environ.c": "char **__environ = 0;",
    "src/env/helper.c": f"extern char **__environ; {HID} void *__libc_malloc(unsigned long); "
                        "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                        "int helper(void) { return inner() + (__libc_malloc(1) != 0); }",
    "src/malloc/malloc.c": f"{HID} void *__libc_malloc(unsigned long n) {{ return (void *)n; }} "
                           "void *malloc(unsigned long n) { return __libc_malloc(n); } "
                           "void free(void *p) { (void)p; }",
    "src/misc/unreached.c": "void *malloc(unsigned long); void *unreached(void) { return malloc(2); }",
    "src/complex/cmul.c": "double _Complex cmul(double _Complex a, double _Complex b) { return a * b; }",
}


def sh(args, what):
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"musl-shared-inventory-test: {what} failed: {r.stderr}")
    return r.stdout


def tree(name, files, dlist=DLIST, link=True, emit_relocs=False):
    """A stand-in build tree: obj/*.lo compiled from FILES (C, or assembly for
    a `.s` name), dynamic.list, and unless not LINK lib/libc.so linked from
    them with its map libc.map."""
    root = os.path.join(work, name)
    los = []
    for rel, src in files.items():
        c = os.path.join(root, "src-c", rel)
        os.makedirs(os.path.dirname(c), exist_ok=True)
        with open(c, "w") as f:
            f.write(src + "\n")
        lo = os.path.join(root, "obj", os.path.splitext(rel)[0] + ".lo")
        os.makedirs(os.path.dirname(lo), exist_ok=True)
        sh(["gcc", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections", "-c", c, "-o", lo], f"gcc on {rel}")
        los.append(os.path.relpath(lo, root))
    with open(os.path.join(root, "dynamic.list"), "w") as f:
        f.write(dlist)
    if link:
        os.makedirs(os.path.join(root, "lib"), exist_ok=True)
        r = subprocess.run(["gcc", "-nostdlib", "-shared", "-Wl,-e,_dlstart_c", "-Wl,--dynamic-list=dynamic.list",
                            "-Wl,-Map,libc.map", *(["-Wl,--emit-relocs"] if emit_relocs else []),
                            "-o", "lib/libc.so", *los, "-lgcc"], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"musl-shared-inventory-test: the stand-in link failed: {r.stderr}")
    return root


def run(root, extra=(), env=None, dlist=None):
    r = subprocess.run([sys.executable, "-I", SCRIPT, root, dlist or os.path.join(root, "dynamic.list"), *extra],
                       capture_output=True, text=True, env=env)
    rep = None
    if r.returncode in (0, 1):
        try:
            rep = json.loads(r.stdout)
        except ValueError:
            pass
    return r.returncode, rep, r.stderr


def fslots(rep):
    return sorted((s["name"], s["object"], s["section"]) for s in (rep or {}).get("pre_handoff", {}).get("function_slots", []))


def symline(lo, name):
    out = sh(["readelf", "-sW", lo], "readelf")
    return next((l.split() for l in out.splitlines() if l.split()[-1:] == [name]), [])


try:
    stock = tree("stock", STOCK)
    mapped = ["--map", os.path.join(stock, "libc.map")]
    rc, rep, err = run(stock, mapped)
    check("the stock shape passes", rc == 0 and rep is not None, (rc, err))
    pre = (rep or {}).get("pre_handoff", {})
    dnames = sorted((d["name"], d["object"]) for d in pre.get("data_slots", []))
    check("the loader's store to and a reached function's read of a listed object are data slots",
          dnames == [("__environ", "ldso/dynlink.lo"), ("__environ", "src/env/helper.lo")], dnames)
    check("the listed object is a defined STT_OBJECT of the stand-in",
          symline(os.path.join(stock, "obj/src/env/__environ.lo"), "__environ")[3:5] == ["OBJECT", "GLOBAL"])
    check("the data symbols the closure reads through a slot are listed once each",
          pre.get("data_symbols") == ["__environ"], pre.get("data_symbols"))
    fns = pre.get("functions", [])
    check("the closure follows a static function, a hidden callee and the loader's own functions",
          {"src/env/helper.lo:inner", "src/env/helper.lo:helper", "src/malloc/malloc.lo:__libc_malloc",
           "ldso/dynlink.lo:__dls3", "ldso/dlstart.lo:_dlstart_c"} <= set(fns), fns)
    check("the hidden callee is hidden in its definition and its declaration",
          symline(os.path.join(stock, "obj/src/malloc/malloc.lo"), "__libc_malloc")[5:6] == ["HIDDEN"]
          and symline(os.path.join(stock, "obj/src/env/helper.lo"), "__libc_malloc")[5:6] == ["HIDDEN"])
    check("a listed function only unreached code calls is not in the closure (control)",
          "src/misc/unreached.lo:unreached" not in fns and pre.get("function_slots") == [], pre)
    check("the inventory lists the map's objects and the loader's undefined references",
          rep is not None and rep["objects"] == 7 and rep["objects_from"] == "map"
          and "src/env/helper.lo" in rep["object_paths"]
          and "helper" in rep["loader_undefined"]["ldso/dynlink.lo"]
          and rep["loader_objects"] == ["ldso/dlstart.lo", "ldso/dynlink.lo"], rep and rep.get("objects"))
    check("the map shows libgcc's member selected", (rep or {}).get("libgcc_members") == ["_muldc3.o"],
          (rep or {}).get("libgcc_members"))
    img = (rep or {}).get("libc_so", {})
    check("the image report has the entry, program header fields and dynamic values",
          img.get("entry") == ["_dlstart_c"]
          and any(p["type"] == "DYNAMIC" and p["vaddr"] > 0 and "RW" in p["flags"] for p in img.get("phdrs", []))
          and any(d["tag"] == "GNU_HASH" or d["tag"] == "HASH" for d in img.get("dynamic", []))
          and all(d["value"] for d in img.get("dynamic", [])), img)
    check("the image's symbolic dynamic relocations name the listed object and unreached code's malloc",
          img.get("symbolic_names") == ["__environ", "malloc"] and "R_X86_64_GLOB_DAT" in img.get("relocs", {}), img)

    # A stale object under obj/ that the map does not name.
    stale = os.path.join(stock, "obj", "src", "malloc", "stale.lo")
    shutil.copy(os.path.join(stock, "obj", "src", "misc", "unreached.lo"), stale)
    rc, rep, err = run(stock, mapped)
    check("with a map, an object the link did not select is not counted",
          rc == 0 and rep["objects"] == 7 and "src/malloc/stale.lo" not in rep["object_paths"], (rc, err))
    rc, rep, err = run(stock)
    check("without a map, the census of obj/ counts it, and says so",
          rc == 0 and rep["objects"] == 8 and rep["objects_from"] == "directory", (rc, err))
    os.remove(stale)

    # GNU ld's short record: the reason on the member's own line.
    with open(os.path.join(stock, "libc.map")) as f:
        text = f.read()
    short = re.sub(r"(libgcc\.a\(_muldc3\.o\))\n\s+", r"\1 ", text)
    with open(os.path.join(stock, "short.map"), "w") as f:
        f.write(short)
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "short.map")])
    check("a map record with the reason on the member's line is parsed",
          short != text and rc == 0 and rep["libgcc_members"] == ["_muldc3.o"], (rc, err, short[:300]))

    emit = tree("emit-relocs", STOCK, emit_relocs=True)
    rc, rep, err = run(emit)
    kinds = set((rep or {}).get("libc_so", {}).get("relocs", {}))
    check("an image linked with --emit-relocs reports only its dynamic tables' relocations",
          rc == 0 and kinds and kinds <= {"R_X86_64_GLOB_DAT", "R_X86_64_JUMP_SLOT", "R_X86_64_RELATIVE",
                                          "R_X86_64_64"}, (rc, kinds))

    mut = dict(STOCK)
    mut["src/env/helper.c"] = ("extern char **__environ; void *malloc(unsigned long); "
                               "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                               "int helper(void) { return inner() + (malloc(1) != 0); }")
    mut["src/malloc/malloc.c"] = (f"{HID} void *__libc_malloc(unsigned long n) {{ return (void *)n; }} "
                                  "__attribute__((noinline)) void free(void *p) { (void)p; } "
                                  "void *malloc(unsigned long n) { free((void *)n); return __libc_malloc(n); }")
    helper = tree("mutant-helper", mut)
    rc, rep, err = run(helper)
    check("a pre-handoff helper's call of the listed malloc fails, and the walk goes on into malloc's call of free",
          rc == 1 and fslots(rep) == [("free", "src/malloc/malloc.lo", ".text.malloc"),
                                      ("malloc", "src/env/helper.lo", ".text.helper")], (rc, fslots(rep)))
    check("the failure names the reference and its site",
          "listed function malloc" in err and "src/env/helper.lo, .text.helper+0x" in err, err)
    fr = dict(os.environ, LC_ALL="fr_FR.UTF-8", LANG="fr_FR.UTF-8")
    rc2, rep2, err2 = run(helper, env=fr)
    check("a non-C locale changes no verdict", rc2 == 1 and fslots(rep2) == fslots(rep), (rc2, err2))
    commented = os.path.join(helper, "commented.list")
    with open(commented, "w") as f:
        f.write("{\n__environ;\n/* malloc is\n   disabled */\nfree;\n};\n")
    rc, rep, err = run(helper, dlist=commented)
    check("a comment in the dynamic list names nothing",
          rc == 1 and "malloc" not in rep["listed"] and "disabled" not in rep["listed"]
          and [s[0] for s in fslots(rep)] == ["free"], (rc, rep and rep["listed"]))

    mut2 = dict(STOCK)
    mut2["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); void *malloc(unsigned long); "
                              "int __dls3(void) { __environ = malloc(8); return helper(); }")
    rc, rep, err = run(tree("mutant-loader", mut2))
    check("the loader's own call of the listed malloc fails",
          rc == 1 and fslots(rep) == [("malloc", "ldso/dynlink.lo", ".text.__dls3")], (rc, fslots(rep)))

    mut3 = dict(STOCK)
    mut3["src/env/helper.c"] = ("void *malloc(unsigned long); typedef void *(*fn)(unsigned long); "
                                "fn volatile table[1] = { malloc }; "
                                "int helper(void) { return table[0](1) != 0; }")
    rc, rep, err = run(tree("mutant-pointer", mut3))
    sl = fslots(rep)
    check("malloc's address in a retained table that reached code reads fails, at the table's relocation",
          rc == 1 and len(sl) == 1 and sl[0][:2] == ("malloc", "src/env/helper.lo") and sl[0][2].startswith(".data"),
          (rc, sl))

    mut4 = dict(STOCK)
    mut4["src/misc/hook.c"] = "void *malloc(unsigned long); void *(*hook)(unsigned long) = malloc;"
    mut4["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); extern void *(*hook)(unsigned long); "
                              "int __dls3(void) { __environ = hook(8); return helper(); }")
    rc, rep, err = run(tree("mutant-hook", mut4, dlist="{\n__environ;\nhook;\nmalloc;\nfree;\n};\n"))
    sl = fslots(rep)
    check("malloc's address in a listed object's initialiser fails; the object is a data slot",
          rc == 1 and [s[:2] for s in sl] == [("malloc", "src/misc/hook.lo")]
          and "hook" in rep["pre_handoff"]["data_symbols"], (rc, sl, rep and rep["pre_handoff"]["data_symbols"]))

    mut5 = dict(STOCK)
    mut5["src/misc/ahelp.s"] = ".text\n.globl ahelp\n.hidden ahelp\nahelp: jmp malloc@PLT"
    mut5["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); "
                              '__attribute__((visibility("hidden"))) int ahelp(void); '
                              "int __dls3(void) { __environ = 0; return helper() + ahelp(); }")
    asm = tree("mutant-asm", mut5)
    rc, rep, err = run(asm)
    check("a hidden assembly label without .type, jumping to malloc, fails",
          symline(os.path.join(asm, "obj/src/misc/ahelp.lo"), "ahelp")[3:4] == ["NOTYPE"]
          and rc == 1 and fslots(rep) == [("malloc", "src/misc/ahelp.lo", ".text")], (rc, fslots(rep)))

    noload = dict(STOCK)
    del noload["ldso/dlstart.c"]
    rc, rep, err = run(tree("no-loader", noload, link=False), ["--no-libc"])
    check("a tree without the loader is an input error", rc == 2 and "no loader object" in err, (rc, err))
    rc, rep, err = run(stock, ["--map"])
    check("an option without its value is a usage error", rc == 2, (rc, err))
    rc, rep, err = run(stock, ["--libc", "--map", os.path.join(stock, "libc.map")])
    check("an option does not take another option as its value", rc == 2, (rc, err))
    rc, rep, err = run(stock, ["--libc", os.path.join(stock, "missing.so")])
    check("a missing image is an input error", rc == 2 and "no file" in err, (rc, err))
    rc, rep, err = run(stock, ["--libc", os.path.join(stock, "obj/src/env/helper.lo")])
    check("a relocatable object given as the image is an input error", rc == 2 and "not an x86-64" in err, (rc, err))
    unlinked = tree("unlinked", STOCK, link=False)
    rc, rep, err = run(unlinked)
    check("no image without --no-libc is an input error", rc == 2 and "no image" in err, (rc, err))
    rc, rep, err = run(unlinked, ["--no-libc"])
    check("--no-libc makes an inventory of the objects only", rc == 0 and "libc_so" not in rep, (rc, err))
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"musl-shared-inventory-test: {count} results")
sys.exit(1 if fails else 0)
