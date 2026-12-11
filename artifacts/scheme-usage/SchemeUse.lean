import FourierMukai
import FourierMukaiSpaces
import FourierMukaiFull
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

/-- A declaration written in the source: not an internal name, an auxiliary recursor, a
`noConfusion` construction, a constructor, a projection, an equation lemma or a `congr_simp`
lemma. -/
def written (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !isAuxRecursor env c && !isNoConfusion env c &&
  !(env.getProjectionFnInfo? c).isSome &&
  !(env.find? c matches some (.ctorInfo _) | some (.recInfo _)) &&
  !(match c with
    | .str _ s => s.startsWith "eq_" || s == "eq_def" || s == "injEq" || s == "inj" ||
        s == "sizeOf_spec" || s == "ctorIdx" || s == "noConfusionType" || s == "congr_simp"
    | _ => false)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `FourierMukai}, {module := `FourierMukaiSpaces},
    {module := `FourierMukaiFull}] {}
  let mods := env.header.moduleNames
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => mods[i.toNat]!
  let mut seeds : Array Name := #[]
  let mut perFile : Std.HashMap Name Nat := {}
  let mut schemeConsts : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some m := modOf c then
      if scheme m then
        perFile := perFile.insert m (perFile.getD m 0 + 1)
        schemeConsts := schemeConsts.push c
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
  -- written declarations, and those not reached from the seeds
  let mut decls : Std.HashMap Name Nat := {}
  let mut unreached : Std.HashMap Name Nat := {}
  for c in schemeConsts do
    if written env c then
      let m := (modOf c).get!
      decls := decls.insert m (decls.getD m 0 + 1)
      unless seen.contains c do unreached := unreached.insert m (unreached.getD m 0 + 1)
  let mut rows : Array (Name × Nat × Nat × Nat × Nat) := #[]
  for (m, n) in perFile.toList do
    rows := rows.push (m, used.getD m 0, n, decls.getD m 0, unreached.getD m 0)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString)
  for (m, u, n, d, r) in rows do
    IO.println s!"{m}\t{u}\t{n}\t{d}\t{r}"
  let sum (f : Name × Nat × Nat × Nat × Nat → Nat) : Nat := rows.foldl (· + f ·) 0
  IO.println s!"TOTAL\t{sum (·.2.1)}\t{sum (·.2.2.1)}\t{sum (·.2.2.2.1)}\t{sum (·.2.2.2.2)}\t\
    files {rows.size}, files with no used constant {(rows.filter (·.2.1 == 0)).size}"
