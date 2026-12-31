/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometry
import DerivedCategoriesAndAlgebraicGeometrySpaces
import Mathlib.Tactic.CrossRefAttribute
import preprints.GL26
import preprints.LP26
import preprints.Lan26k
import preprints.Lan26m
import preprints.Spaces.GL26
import preprints.Spaces.GL26b
import preprints.Spaces.LP26
import preprints.Spaces.Lan26k
import preprints.Spaces.Lan26l

/-!
# The trusted base of the paper results

The constants on whose meaning the statements of the paper results depend, in the library as
`DerivedCategoriesAndAlgebraicGeometrySpaces` builds it, written to
`artifacts/trusted-base/trusted-base.tsv`:

    lake build DerivedCategoriesAndAlgebraicGeometrySpaces preprints preprintsSpaces
    lake env lean artifacts/trusted-base/TrustedBase.lean

With `DerivedCategoriesAndAlgebraicGeometryFull` and the modules of `preprints/Full/` imported too,
the same run covers the whole library and writes
`artifacts/trusted-base/trusted-base-full.tsv`.

The roots are the declarations tagged `@[paper …]` and the theorems of `preprints/`, the statements
the comparator checks: a statement of `preprints/` may be written with other definitions than the
tagged declaration that proves it.  From the type of each root, the walk
follows the types and values of definitions and the types of inductive types and of their
constructors, closed under the same.  It stops at theorems, since a proof does not change what
a statement means, and at constants outside the library and AxiomMath (Mathlib's and Lean's).
A line of the output gives the module, the kind (`def`, `inductive`, `constructor`, `opaque`,
`AXIOM`), the name and the Stacks tags of the declaration (`@[stacks …]`, or `-`) of a constant
written for this library.  Those of the files taken from AxiomMath, which its notice at the head
of a file marks, are counted and not listed.
-/

open Lean

namespace TrustedBase

/-- The module of a constant of `env`, or `.anonymous`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

/-- The parts of the library: the first components of its modules. -/
def parts : List Name :=
  [`Preliminaries, `SchemeTheory, `AlgebraicSpaceTheory, `TriangulatedCategories,
    `DerivedCategoriesInGeometry, `TopicsForDerivedCategoriesInGeometry]

/-- The modules of the environment that are taken from AxiomMath: the head of the file says so. -/
def takenModules (env : Environment) : IO NameSet := do
  let mut out : NameSet := {}
  for m in env.header.moduleNames do
    if parts.contains m.getRoot then
      let text ← IO.FS.readFile (modToFilePath "library" m "lean")
      if ["From", "Added to"].any fun s ↦
          text.startsWith s!"/-\n{s} AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit " then
        out := out.insert m
  return out

/-- Whether a constant is defined in the library or in `preprints/`, by the root of its module. -/
def isHere (env : Environment) (n : Name) : Bool :=
  let root := (moduleOf env n).getRoot
  parts.contains root || root == `preprints

/-- The theorems of the modules of `preprints/`: the statements the comparator checks. -/
def comparatorStatements (env : Environment) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let modules := env.header.moduleNames
  for i in [:modules.size] do
    if modules[i]!.getRoot == `preprints then
      for ci in env.header.moduleData[i]!.constants do
        if ci matches .thmInfo _ then
          unless ci.name.isInternalDetail do out := out.push ci.name
  return out

/-- The trusted base of `roots` (see the module docstring). -/
def walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut base : NameSet := {}
  let mut todo : Array Name := #[]
  for r in roots do
    if let some ci := env.find? r then
      todo := todo ++ ci.type.getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if base.contains n || !isHere env n then continue
    let some ci := env.find? n | continue
    if ci matches .thmInfo _ then continue
    base := base.insert n
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      todo := todo ++ v.getUsedConstants
    if let .inductInfo ii := ci then
      todo := todo ++ ii.ctors.toArray
  return base

/-- The kind of a constant, as written in the output. -/
def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .opaqueInfo _ => "opaque" | .axiomInfo _ => "AXIOM" | .recInfo _ => "recursor"
  | _ => "other"

end TrustedBase

open TrustedBase in
/-- Computes the trusted base and writes `artifacts/trusted-base/trusted-base.tsv`, or
`trusted-base-full.tsv` when `DerivedCategoriesAndAlgebraicGeometryFull` is imported. -/
def writeTrustedBase : CoreM Unit := do
  let env ← getEnv
  let tagged := (DCAG.Tags.paperTags env).map (·.declName) |>.filter env.contains
  let statements := comparatorStatements env
  let roots := tagged ++ statements
  let base := walk env roots
  let taken ← takenModules env
  let mut stacksOf : NameMap (Array String) := {}
  for i in [:env.header.modules.size] do
    for t in Mathlib.CrossRef.tagExt.getModuleEntries env i do
      if t.database == .stacks then
        stacksOf := stacksOf.insert t.declName ((stacksOf.getD t.declName #[]).push t.tag)
  let mut lines : Array String := #[]
  for n in base.toArray do
    let some ci := env.find? n | continue
    if taken.contains (moduleOf env n) then continue
    let tags := stacksOf.getD n #[]
    lines := lines.push <| "\t".intercalate [(moduleOf env n).toString, kind ci, n.toString,
      if tags.isEmpty then "-" else ",".intercalate tags.toList]
  let full := env.header.moduleNames.contains `DerivedCategoriesAndAlgebraicGeometryFull
  IO.FS.writeFile s!"artifacts/trusted-base/trusted-base{if full then "-full" else ""}.tsv" <|
    "module\tkind\tname\tstacks\n" ++ "\n".intercalate (lines.qsort (· < ·)).toList ++ "\n"
  IO.println s!"{tagged.size} tagged declarations, {statements.size} statements of preprints/"
  IO.println s!"{base.size} constants in the trusted base, {lines.size} of them written for this library"

#eval writeTrustedBase
