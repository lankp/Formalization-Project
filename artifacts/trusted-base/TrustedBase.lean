/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai
import FourierMukaiSpaces
import Mathlib.Tactic.CrossRefAttribute

/-!
# The trusted base of the paper results

The constants on whose meaning the statements of the paper results depend, in the library as
`FourierMukaiSpaces` builds it, written to `artifacts/trusted-base/trusted-base.tsv`:

    lake env lean artifacts/trusted-base/TrustedBase.lean

The roots are the declarations tagged `@[paper …]`.  From the type of each root, the walk
follows the types and values of definitions and the types of inductive types and of their
constructors, closed under the same.  It stops at theorems, since a proof does not change what
a statement means, and at constants outside the library and AxiomMath (Mathlib's and Lean's).
A constant of AxiomMath is on the *interface* when the type of a root, or the type or value of a
constant of the library in the trusted base, mentions it, and in the *interior* otherwise.

A line of the output gives the module, the kind (`def`, `inductive`, `constructor`, `opaque`,
`AXIOM`), the place (`library`, or for AxiomMath `interface` or `interior`), the name, the Stacks
tags of the declaration (`@[stacks …]`, or `-`), and whether `results/AXIOMMATH_MAP.md` or
`results/AXIOMMATH_TAGS.md` names it (`listed`, or `-`).
-/

open Lean

namespace TrustedBase

/-- The module of a constant of `env`, or `.anonymous`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Whether a constant is the library's or AxiomMath's, by the root of its module. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  [`FourierMukai, `Stacks, `StacksCore, `StacksFrontier].contains (moduleOf env n).getRoot

/-- The trusted base of `roots` and its interface (see the module docstring). -/
def walk (env : Environment) (roots : Array Name) : NameSet × NameSet := Id.run do
  let mut base : NameSet := {}
  let mut interface : NameSet := {}
  let mut todo : Array Name := #[]
  for r in roots do
    if let some ci := env.find? r then
      todo := todo ++ ci.type.getUsedConstants
      for c in ci.type.getUsedConstants do
        interface := interface.insert c
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if base.contains n || !isOurs env n then continue
    let some ci := env.find? n | continue
    if ci matches .thmInfo _ then continue
    base := base.insert n
    let mut next := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      next := next ++ v.getUsedConstants
    if let .inductInfo ii := ci then
      next := next ++ ii.ctors.toArray
    if (moduleOf env n).getRoot == `FourierMukai then
      for c in next do
        interface := interface.insert c
    todo := todo ++ next
  return (base, interface)

/-- Whether `text` mentions `s` as a whole name: not inside a longer identifier. -/
def mentions (text s : String) : Bool :=
  let ident (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\''
  let parts := text.splitOn s
  (List.range (parts.length - 1)).any fun k =>
    !((parts[k]!).back |> ident) && !((parts[k + 1]!).front |> ident)

/-- The kind of a constant, as written in the output. -/
def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .opaqueInfo _ => "opaque" | .axiomInfo _ => "AXIOM" | .recInfo _ => "recursor"
  | _ => "other"

end TrustedBase

open TrustedBase in
/-- Computes the trusted base and writes `artifacts/trusted-base/trusted-base.tsv`. -/
def writeTrustedBase : CoreM Unit := do
  let env ← getEnv
  let roots := (RelativeFM.Tags.paperTags env).map (·.declName) |>.filter env.contains
  let (base, interface) := walk env roots
  let mut stacksOf : NameMap (Array String) := {}
  for i in [:env.header.moduleNames.size] do
    for t in Mathlib.CrossRef.tagExt.getModuleEntries env i do
      if t.database == .stacks then
        stacksOf := stacksOf.insert t.declName ((stacksOf.getD t.declName #[]).push t.tag)
  let review := (← IO.FS.readFile "results/AXIOMMATH_MAP.md") ++
    (← IO.FS.readFile "results/AXIOMMATH_TAGS.md")
  let mut lines : Array String := #[]
  for n in base.toArray do
    let some ci := env.find? n | continue
    let names := [n, n.replacePrefix `AlgebraicGeometry.Space .anonymous,
      n.replacePrefix `AlgebraicGeometry .anonymous]
    let listed := names.any (mentions review ·.toString)
    let tags := stacksOf.getD n #[]
    lines := lines.push <| "\t".intercalate [(moduleOf env n).toString, kind ci,
      if (moduleOf env n).getRoot == `FourierMukai then "library"
        else if interface.contains n then "interface" else "interior", n.toString,
      if tags.isEmpty then "-" else ",".intercalate tags.toList, if listed then "listed" else "-"]
  IO.FS.writeFile "artifacts/trusted-base/trusted-base.tsv" <|
    "module\tkind\tplace\tname\tstacks\treview\n" ++
      "\n".intercalate (lines.qsort (· < ·)).toList ++ "\n"
  IO.println s!"{roots.size} paper results, {base.size} constants in the trusted base"

#eval writeTrustedBase
