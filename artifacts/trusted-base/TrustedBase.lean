/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometry
import DerivedCategoriesAndAlgebraicGeometrySpaces
import Mathlib.Tactic.CrossRefAttribute
import Preprints.GL26
import Preprints.LP26
import Preprints.Lan26k
import Preprints.Lan26m
import Preprints.Spaces.GL26
import Preprints.Spaces.GL26b
import Preprints.Spaces.LP26
import Preprints.Spaces.Lan26k
import Preprints.Spaces.Lan26l

/-!
# The trusted base of the paper results

The constants on whose meaning the statements of the paper results depend, in the library as
`DerivedCategoriesAndAlgebraicGeometrySpaces` builds it, written to
`artifacts/trusted-base/trusted-base.tsv`:

    lake build DerivedCategoriesAndAlgebraicGeometrySpaces Preprints PreprintsSpaces
    lake env lean artifacts/trusted-base/TrustedBase.lean

With `DerivedCategoriesAndAlgebraicGeometryFull` and the modules of `Preprints/Full/` imported too,
the same run covers the whole library and writes
`artifacts/trusted-base/trusted-base-full.tsv`.

The roots are the declarations tagged `@[paper …]` and the theorems of `Preprints/`, the statements
the comparator checks: a statement of `Preprints/` may be written with other definitions than the
tagged declaration that proves it.  From the type of each root, the walk
follows the types and values of definitions and the types of inductive types and of their
constructors, closed under the same.  It stops at theorems, since a proof does not change what
a statement means, and at constants outside the library and AxiomMath (Mathlib's and Lean's).
A constant of AxiomMath is on the *interface* when the type of a root, or the type or value of a
constant of the library in the trusted base, mentions it, and in the *interior* otherwise.

A line of the output gives the module, the kind (`def`, `inductive`, `constructor`, `opaque`,
`AXIOM`), the place (`library`, or for AxiomMath `interface` or `interior`), the name, the Stacks
tags of the declaration (`@[stacks …]`, or `-`), and the review: `listed` when a table row of
`results/AXIOMMATH_MAP.md` or `results/AXIOMMATH_TAGS.md` names the constant in its AxiomMath
column, `read` when a row of `artifacts/trusted-base/INTERIOR.md` names it in its column
`constant`, and `-` otherwise.

A row names a constant when an identifier in a code span of that column resolves to it by the
conventions of `results/AXIOMMATH_MAP.md`, as Lean resolves it inside `namespace
AlgebraicGeometry.Space`: in `AlgebraicGeometry.Space`, else in `AlgebraicGeometry`, else the
identifier itself, the first of these that is a constant of AxiomMath, where one whose module is a
file the row names comes first.  A hygienic name, which `irreducible_def` generates, is matched by
the whole code span as printed.  The AxiomMath column of a table is the one whose header contains
"AxiomMath" (other than "AxiomMath coverage under other tags", which cites declarations under other
tags) or is "declaration" or "model".  Universe annotations `.{…}` and paths contribute no name.
The constants of AxiomMath in the trusted base marked `-` are printed.
-/

open Lean

namespace TrustedBase

/-- The module of a constant of `env`, or `.anonymous`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

/-- The modules taken from AxiomMath, each with its file in AxiomMath's repository. -/
def taken : Std.HashMap String String :=
  .ofList <| ((include_str "../../results/axiommath-files.tsv").splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | m :: file :: _ => some (m, file)
    | _ => none

/-- Whether a constant is AxiomMath's, by its module. -/
def isAxiomMath (env : Environment) (n : Name) : Bool :=
  taken.contains (moduleOf env n).toString

/-- Whether a constant is the library's or one of `Preprints/`, by the root of its module. -/
def isLibrary (env : Environment) (n : Name) : Bool :=
  [`Preliminaries, `SchemeTheory, `AlgebraicSpaceTheory, `TriangulatedCategories, `DerivedCategoriesInGeometry,
    `TopicsForDerivedCategoriesInGeometry, `Preprints].contains (moduleOf env n).getRoot && !isAxiomMath env n

/-- The theorems of the modules of `Preprints/`: the statements the comparator checks. -/
def comparatorStatements (env : Environment) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let modules := env.header.moduleNames
  for i in [:modules.size] do
    if modules[i]!.getRoot == `Preprints then
      for ci in env.header.moduleData[i]!.constants do
        if ci matches .thmInfo _ then
          unless ci.name.isInternalDetail do out := out.push ci.name
  return out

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
    if base.contains n || !(isLibrary env n || isAxiomMath env n) then continue
    let some ci := env.find? n | continue
    if ci matches .thmInfo _ then continue
    base := base.insert n
    let mut next := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      next := next ++ v.getUsedConstants
    if let .inductInfo ii := ci then
      next := next ++ ii.ctors.toArray
    if isLibrary env n then
      for c in next do
        interface := interface.insert c
    todo := todo ++ next
  return (base, interface)

/-- The cells of a row of a Markdown table: the pieces between unescaped `|`. -/
def cells (line : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut prev := ' '
  for c in line.toList do
    if c == '|' && prev != '\\' then
      out := out.push (String.ofList cur.reverse)
      cur := []
    else
      cur := c :: cur
    prev := c
  out := out.push (String.ofList cur.reverse)
  return out.extract 1 (out.size - 1)

/-- Whether the cells are the separator row `|---|---|` under a table header. -/
def isSeparator (cs : Array String) : Bool :=
  !cs.isEmpty && cs.all fun c =>
    let t := c.toList.filter (· != ' ')
    !t.isEmpty && t.all fun ch => ch == '-' || ch == ':'

/-- The pieces of a string between the odd and even backticks: its code spans. -/
def oddElems : List String → List String
  | _ :: b :: rest => b :: oddElems rest
  | _ => []

/-- Whether `c` can occur in an identifier as written in the review list. -/
def identChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?' ||
    isLetterLike c || isSubScriptAlnum c

/-- The identifiers of a code span, without leading and trailing dots (so `Modules.{u}` gives
`Modules`); a path (containing `/`) gives none. -/
def identifiers (s : String) : List String := Id.run do
  if s.contains '/' then return []
  let mut out : List String := []
  let mut cur : List Char := []
  for c in s.toList ++ [' '] do
    if identChar c then
      cur := c :: cur
    else
      let t := (cur.reverse.dropWhile (· == '.')).reverse.dropWhile (· == '.')
      if !t.isEmpty then out := String.ofList t.reverse :: out
      cur := []
  return out.reverse

/-- Whether AxiomMath's file of `n` is one of the files `files` (paths, possibly relative). -/
def inFiles (env : Environment) (files : List String) (n : Name) : Bool :=
  let path := taken.getD (moduleOf env n).toString ""
  files.any fun f => path == f || path.endsWith ("/" ++ f)

/-- The constant of AxiomMath an identifier of the review list names, by the conventions of
`results/AXIOMMATH_MAP.md`, as Lean resolves it inside `namespace AlgebraicGeometry.Space`: in
`AlgebraicGeometry.Space`, else in `AlgebraicGeometry`, else the identifier itself; of these,
one in a file the row names (`files`) comes first.  A name with numeric components (a hygienic
name, which `irreducible_def` generates) is looked up by its printed form in `printed`. -/
def resolve (env : Environment) (printed : Std.HashMap String Name) (files : List String)
    (s : String) : Option Name :=
  let found := ["AlgebraicGeometry.Space." ++ s, "AlgebraicGeometry." ++ s, s].map String.toName
    |>.filter fun m => env.contains m && isAxiomMath env m
  (found.find? (inFiles env files) <|> found.head?) <|> printed[s]?

/-- Whether `s` contains `t`. -/
def hasInfix (s t : String) : Bool := (s.splitOn t).length > 1

/-- The constants of AxiomMath named in the column `key` (a test on the lowercase header, without
spaces) of the Markdown tables of `text`. -/
def namedIn (env : Environment) (printed : Std.HashMap String Name) (text : String)
    (key : String → Bool) : NameSet := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut out : NameSet := {}
  let mut col : Option Nat := none
  for i in [:lines.size] do
    let l := lines[i]!
    if !l.startsWith "|" then
      col := none
      continue
    let cs := cells l
    if isSeparator cs then continue
    if i + 1 < lines.size && isSeparator (cells lines[i + 1]!) then
      col := cs.findIdx? fun h => key (String.ofList (h.toList.filter (· != ' '))).toLower
      continue
    let some j := col | continue
    let some cell := cs[j]? | continue
    let files := cs.toList.flatMap fun c =>
      (oddElems (c.splitOn "`")).filter (·.endsWith ".lean")
    for span in oddElems (cell.splitOn "`") do
      if let some n := printed[span]? then
        out := out.insert n
      for t in identifiers span do
        if let some n := resolve env printed files t then
          out := out.insert n
  return out

/-- Whether a header (lowercase, without spaces) is the AxiomMath column of a table of the review
list. -/
def isReviewColumn (h : String) : Bool :=
  (hasInfix h "axiommath" && !hasInfix h "coverage") || h == "declaration" || h == "model"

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
  let (base, interface) := walk env roots
  let mut stacksOf : NameMap (Array String) := {}
  for i in [:env.header.modules.size] do
    for t in Mathlib.CrossRef.tagExt.getModuleEntries env i do
      if t.database == .stacks then
        stacksOf := stacksOf.insert t.declName ((stacksOf.getD t.declName #[]).push t.tag)
  let printed : Std.HashMap String Name :=
    base.foldl (fun m n => if isAxiomMath env n then m.insert n.toString n else m) {}
  let review := namedIn env printed ((← IO.FS.readFile "results/AXIOMMATH_MAP.md") ++ "\n" ++
    (← IO.FS.readFile "results/AXIOMMATH_TAGS.md")) isReviewColumn
  let read := namedIn env printed (← IO.FS.readFile "artifacts/trusted-base/INTERIOR.md")
    (· == "constant")
  let mut unread : Array Name := #[]
  let mut lines : Array String := #[]
  for n in base.toArray do
    let some ci := env.find? n | continue
    let mark := if review.contains n then "listed" else if read.contains n then "read" else "-"
    if isAxiomMath env n && mark == "-" then unread := unread.push n
    let tags := stacksOf.getD n #[]
    lines := lines.push <| "\t".intercalate [(moduleOf env n).toString, kind ci,
      if isLibrary env n then "library"
        else if interface.contains n then "interface" else "interior", n.toString,
      if tags.isEmpty then "-" else ",".intercalate tags.toList, mark]
  let full := env.header.moduleNames.contains `DerivedCategoriesAndAlgebraicGeometryFull
  IO.FS.writeFile s!"artifacts/trusted-base/trusted-base{if full then "-full" else ""}.tsv" <|
    "module\tkind\tplace\tname\tstacks\treview\n" ++
      "\n".intercalate (lines.qsort (· < ·)).toList ++ "\n"
  IO.println s!"{tagged.size} tagged declarations, {statements.size} statements of Preprints/"
  IO.println s!"{base.size} constants in the trusted base"
  IO.println s!"{unread.size} constants of AxiomMath without a row:"
  for n in unread.qsort Name.lt do
    IO.println s!"  {n}"

#eval writeTrustedBase
