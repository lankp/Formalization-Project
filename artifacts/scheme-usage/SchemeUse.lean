import FourierMukai
import FourierMukaiSpaces
open Lean

/-- Our modules, except the root import files. -/
def ours (m : Name) : Bool :=
  m.getRoot == `FourierMukai && m != `FourierMukai

def scheme (m : Name) : Bool := (`FourierMukai.Scheme).isPrefixOf m

/-- Names written after `#check @` or `#check` (or `#print axioms`) in the given files: the pinned statements. -/
def namesIn (files : List String) : IO (Array Name) := do
  let mut out := #[]
  for f in files do
    for line in (← IO.FS.lines f) do
      for pre in ["#print axioms ", "#check @", "#check "] do
        if line.startsWith pre then
          let rest := (line.drop pre.length).takeWhile (fun c => !c.isWhitespace && c != ')')
          unless rest.isEmpty do out := out.push rest.toName
  return out

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `FourierMukai}, {module := `FourierMukaiSpaces}] {}
  let mods := env.header.moduleNames
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => mods[i.toNat]!
  let mut seeds : Array Name := #[]
  let mut perFile : Std.HashMap Name Nat := {}
  for (c, _) in env.constants.map₁.toList do
    if let some m := modOf c then
      if scheme m then perFile := perFile.insert m (perFile.getD m 0 + 1)
      else if ours m then seeds := seeds.push c
  -- names used by the audits and the statement checks
  for n in ← namesIn args do
    if env.contains n then seeds := seeds.push n
  let mut seen : NameSet := {}
  let mut used : Std.HashMap Name Nat := {}
  let mut stack := seeds
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some m := modOf c then
      if scheme m then used := used.insert m (used.getD m 0 + 1)
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then
          if let some m := modOf d then
            if ours m || scheme m then stack := stack.push d
  let mut total := 0
  let mut usedTotal := 0
  let mut rows : Array (Name × Nat × Nat) := #[]
  for (m, n) in perFile.toList do
    total := total + n
    let u := used.getD m 0
    usedTotal := usedTotal + u
    rows := rows.push (m, u, n)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString)
  for (m, u, n) in rows do
    IO.println s!"{m}\t{u}\t{n}"
  IO.println s!"TOTAL\t{usedTotal}\t{total}\tfiles {rows.size}, files with no used constant {(rows.filter (·.2.1 == 0)).size}"
