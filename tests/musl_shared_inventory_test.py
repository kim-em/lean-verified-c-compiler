"""Unit tests of scripts/musl_shared_inventory.py (docs/design/MUSL-SHARED.md,
MUSL-SH-2; run by tests/run.sh, area scripts), on a stand-in musl tree that
the host gcc compiles as musl does (`-fPIC -ffunction-sections
-fdata-sections`), so the tests need no musl build. Checked: the stock
shape passes, with the loader's own read of a listed object and a reached
function's read of it reported as data slots; a mutant whose pre-handoff
helper calls the preemptible `malloc` fails, naming it, and so does one
whose loader calls it directly; a listed function that only unreached code
calls is not in the closure (the control); the closure follows a static
function, a function pointer in reached data, and nothing past a listed
function's own body; the inventory counts the objects and finds the
loader's undefined references; a tree without the loader, and a bad
command line, are usage or input errors (exit 2), not verdicts. Prints one
PASS/FAIL line per test, then "musl-shared-inventory-test: N results";
exits 1 if any fails. Scratch goes to $TMPDIR, else /var/tmp.
Usage: python3 -I tests/musl_shared_inventory_test.py"""
import json
import os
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

# The loader calls `helper` and reads `__environ`; `helper` reads `__environ`
# (getenv's shape), calls a static function and stores a function pointer that
# reached data holds; `unreached` calls `malloc` but nothing reached calls it.
STOCK = {
    "ldso/dynlink.c": "extern char **__environ; int helper(void); "
                      "int __dls3(void) { __environ = 0; return helper(); }",
    "ldso/dlstart.c": "int __dls3(void); int _dlstart_c(void) { return __dls3(); }",
    "src/env/helper.c": "extern char **__environ; void *__libc_malloc(unsigned long); "
                        "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                        "int helper(void) { return inner() + (__libc_malloc(1) != 0); }",
    "src/malloc/malloc.c": "void *__libc_malloc(unsigned long n) { return (void *)n; } "
                           "void *malloc(unsigned long n) { return __libc_malloc(n); } "
                           "void free(void *p) { (void)p; }",
    "src/misc/unreached.c": "void *malloc(unsigned long); void *unreached(void) { return malloc(2); }",
}


def tree(name, files):
    """A stand-in build tree: obj/*.lo compiled from FILES, and dynamic.list."""
    root = os.path.join(work, name)
    for rel, src in files.items():
        c = os.path.join(root, "src-c", rel)
        os.makedirs(os.path.dirname(c), exist_ok=True)
        with open(c, "w") as f:
            f.write(src + "\n")
        lo = os.path.join(root, "obj", rel[:-2] + ".lo")
        os.makedirs(os.path.dirname(lo), exist_ok=True)
        r = subprocess.run(["gcc", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections", "-c", c, "-o", lo],
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"musl-shared-inventory-test: gcc failed on {rel}: {r.stderr}")
    with open(os.path.join(root, "dynamic.list"), "w") as f:
        f.write(DLIST)
    return root


def run(root, extra=()):
    r = subprocess.run([sys.executable, "-I", SCRIPT, root, os.path.join(root, "dynamic.list"), *extra],
                       capture_output=True, text=True)
    rep = None
    if r.returncode in (0, 1):
        try:
            rep = json.loads(r.stdout)
        except ValueError:
            pass
    return r.returncode, rep, r.stderr


try:
    stock = tree("stock", STOCK)
    rc, rep, err = run(stock)
    check("the stock shape passes", rc == 0 and rep is not None, (rc, err))
    pre = (rep or {}).get("pre_handoff", {})
    dnames = sorted((d["name"], d["object"]) for d in pre.get("data_slots", []))
    check("the loader's and a reached function's reads of a listed object are data slots",
          dnames == [("__environ", "ldso/dynlink.lo"), ("__environ", "src/env/helper.lo")], dnames)
    fns = pre.get("functions", [])
    check("the closure follows a static function and a hidden callee",
          "inner" in fns and "helper" in fns and "__libc_malloc" in fns, fns)
    check("a listed function only unreached code calls is not in the closure (control)",
          "unreached" not in fns and pre.get("function_slots") == [], pre)
    check("the inventory counts the objects and the loader's undefined references",
          rep is not None and rep["objects"] == 5 and "helper" in rep["loader_undefined"]["ldso/dynlink.lo"]
          and rep["loader_objects"] == ["ldso/dlstart.lo", "ldso/dynlink.lo"], rep and rep.get("objects"))

    mut = dict(STOCK)
    mut["src/env/helper.c"] = ("extern char **__environ; void *malloc(unsigned long); "
                               "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                               "int helper(void) { return inner() + (malloc(1) != 0); }")
    rc, rep, err = run(tree("mutant-helper", mut))
    slots = [s["name"] for s in (rep or {}).get("pre_handoff", {}).get("function_slots", [])]
    check("a pre-handoff helper's call of the preemptible malloc fails", rc == 1 and slots == ["malloc"], (rc, slots))
    check("the failure names the call", "preemptible malloc" in err and "helper" in err, err)

    mut2 = dict(STOCK)
    mut2["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); void *malloc(unsigned long); "
                              "int __dls3(void) { __environ = malloc(8); return helper(); }")
    rc, rep, err = run(tree("mutant-loader", mut2))
    slots = [s["object"] for s in (rep or {}).get("pre_handoff", {}).get("function_slots", [])]
    check("the loader's own call of the preemptible malloc fails", rc == 1 and slots == ["ldso/dynlink.lo"],
          (rc, slots))

    mut3 = dict(STOCK)
    mut3["src/env/helper.c"] = ("void *malloc(unsigned long); typedef void *(*fn)(unsigned long); "
                                "static fn const table[1] = { malloc }; fn volatile sink; "
                                "int helper(void) { sink = table[0]; return 0; }")
    rc, rep, err = run(tree("mutant-pointer", mut3))
    slots = [s["name"] for s in (rep or {}).get("pre_handoff", {}).get("function_slots", [])]
    check("a preemptible malloc's address in reached data fails", rc == 1 and slots == ["malloc"], (rc, slots))

    noload = dict(STOCK)
    del noload["ldso/dlstart.c"]
    rc, rep, err = run(tree("no-loader", noload))
    check("a tree without the loader is an input error", rc == 2 and "no loader object" in err, (rc, err))
    rc, rep, err = run(stock, ["--map"])
    check("an option without its value is a usage error", rc == 2, (rc, err))
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"musl-shared-inventory-test: {count} results")
sys.exit(1 if fails else 0)
