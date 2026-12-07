#!/usr/bin/env python3
"""From SchemeUse's output (module, used, total per Scheme module) and the import lines of the
package's sources, the Scheme modules that can be deleted: no constant used, and every module
importing it is deletable too (the root import file FourierMukai.lean aside).

    python3 deletable.py <package dir> <SchemeUse output>
"""
import os, re, sys

pkg, out = sys.argv[1], sys.argv[2]
used = {}
for line in open(out):
    parts = line.rstrip("\n").split("\t")
    if len(parts) >= 3 and parts[0].startswith("FourierMukai.Scheme"):
        used[parts[0]] = int(parts[1])
imp = re.compile(r'^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)
importers = {}
for root, _, files in os.walk(pkg):
    if "/.lake" in root or "/coordination" in root:
        continue
    for f in files:
        if not f.endswith(".lean"):
            continue
        path = os.path.join(root, f)
        mod = os.path.relpath(path, pkg)[:-5].replace("/", ".")
        for m in imp.findall(open(path, encoding="utf8").read()):
            importers.setdefault(m, set()).add(mod)
D = {m for m, u in used.items() if u == 0}
changed = True
while changed:
    changed = False
    for m in sorted(D):
        bad = [i for i in importers.get(m, ()) if i not in D and i != "FourierMukai"]
        if bad:
            D.discard(m); changed = True
print(f"{len(used)} Scheme modules, {sum(1 for u in used.values() if u == 0)} with no used constant, {len(D)} deletable")
for m in sorted(D):
    print("deletable", m)
for m in sorted(m for m, u in used.items() if u == 0 and m not in D):
    print("unused but imported by a kept module", m, sorted(i for i in importers.get(m, ()) if i not in D))
