"""Report the exact OAI import closure and Lake certificate manifests of a built theorem."""
import hashlib
from pathlib import Path
import re
import sys

base = Path(".lake/build/plane-coloring")
modules = []
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"project-module (OAI\..+)", line)
    if m:
        modules.append(Path(m[1].replace(".", "/")+".lean"))
if not modules or len(modules) != len(set(modules)):
    sys.exit("No closure or duplicate module name")
if Path("OAI/Geometry/PlaneColoring/Erdos508.lean") not in modules:
    sys.exit("Unexpected closure root")
original, generated = [], []
for path in sorted(modules):
    gen = base / "lean" / path
    if path.is_file() == gen.is_file():
        sys.exit(f"Missing or shadowed file {path}")
    if path.is_file():
        original.append(path)
    else:
        generated.append(gen)
certs = set()
gen_manifest = set()
for file in sorted(base.glob("*.outputs")):
    for rel in file.read_text().splitlines():
        p = Path(rel)
        if p.is_absolute() or ".." in p.parts:
            sys.exit("Invalid path in output manifest")
        if rel.startswith("certs/"):
            certs.add(base / p)
        if rel.startswith("lean/") and rel.endswith(".lean"):
            gen_manifest.add(base / p)
if not certs or not set(generated).issubset(gen_manifest):
    sys.exit("Missing compiler inputs")

def summarize(name, paths):
    state = hashlib.sha256()
    total = 0
    for path in sorted(paths, key=lambda x: x.as_posix()):
        total += path.stat().st_size
        with path.open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        state.update((digest+"  "+path.as_posix()+"\n").encode("utf-8"))
    print(name, "files",len(paths),"bytes",total,"sha256",state.hexdigest())

print("OAI import closure",len(modules))
summarize("OAI checked in",original)
summarize("OAI generated",generated)
if set(generated) != gen_manifest:
    summarize("Lake Lean outputs",gen_manifest)
summarize("Lake certificate outputs",certs)
