"""Print all project modules in dependency (topological) order."""
import pathlib, re
root = pathlib.Path(".")
mods = {}
for p in list(root.glob("TorquatoStillinger/**/*.lean")) + [root / "TorquatoStillinger.lean"]:
    name = str(p.with_suffix("")).replace("/", ".")
    deps = [m for m in re.findall(r"^(?:public )?import (\S+)", p.read_text(), re.M) if m.startswith("TorquatoStillinger")]
    mods[name] = deps
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in mods.get(m, []): visit(d)
    order.append(m)
for m in sorted(mods): visit(m)
print("\n".join(order))
