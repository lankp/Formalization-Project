/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs

/-!
# `f`-perfect and `f`-quasi-perfect objects over algebraic spaces

This file has the lemmas on these two notions, with `D_qc`, `D^b_qc`, `Perf`, `Lf^*`, `Rf_*` and
`⊗^L` for algebraic spaces from
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean`,
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Functors.lean`).  The
definitions are in `library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/Defs.lean`.

For a morphism `f : Y ⟶ X` of algebraic spaces and `E ∈ D_qc(Y)`:

* `E` is **`f`-perfect** if `E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every `A ∈ D^b_qc(X)`;
* `E` is **`f`-quasi-perfect** ([GL26, Definition 5.1]) if `Rf_*(E ⊗^L P) ∈ Perf(X)` for every
  `P ∈ Perf(Y)`.

The notion `IsPerfectRelativeTo` ([Stacks, Tag 0DKN]) is another one: `f` is flat and locally of
finite presentation, and `E` is pseudo-coherent of locally finite Tor dimension over `X`.  For
quasi-compact quasi-separated `Y` and `X` a pseudo-coherent complex is perfect in this sense if and
only if it is `f`-perfect: `isPerfectRelativeToCanonical_iff_isRelativelyPerfect`
(`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/StacksComparison.lean`).

## Implementation notes

The conditions are imposed for every morphism `f`; quasi-perfect objects are usually considered for
morphisms of quasi-compact quasi-separated algebraic spaces.

## References

* [GL26, Definition 4.1]
* [GL26, Definition 5.1]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- `E` is `f`-perfect if and only if `E ∈ D_qc(Y)` and `E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every
`A ∈ D^b_qc(X)`. -/
theorem isRelativelyPerfect_iff {f : Y ⟶ X} {E : D B S hS Y} :
    IsRelativelyPerfect f E ↔
      Dqc Y E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc Y (tensorObj E ((pull f).obj A)) :=
  Iff.rfl

/-- An `f`-perfect complex has quasi-coherent cohomology. -/
theorem IsRelativelyPerfect.dqc {f : Y ⟶ X} {E : D B S hS Y} (h : IsRelativelyPerfect f E) :
    Dqc Y E :=
  h.1

/-- If `E` is `f`-perfect and `A ∈ D^b_qc(X)`, then `E ⊗^L Lf^*A ∈ D^b_qc(Y)`. -/
theorem IsRelativelyPerfect.dbqc_tensorObj_pull {f : Y ⟶ X} {E : D B S hS Y}
    (h : IsRelativelyPerfect f E) {A : D B S hS X} (hA : Dbqc X A) :
    Dbqc Y (tensorObj E ((pull f).obj A)) :=
  h.2 A hA

/-- `E` is `f`-quasi-perfect if and only if `E ∈ D_qc(Y)` and `Rf_*(E ⊗^L P) ∈ Perf(X)` for every
`P ∈ Perf(Y)`. -/
theorem isQuasiPerfect_iff {f : Y ⟶ X} {E : D B S hS Y} :
    IsQuasiPerfect f E ↔
      Dqc Y E ∧ ∀ P : D B S hS Y, Perf Y P → Perf X ((push f).obj (tensorObj E P)) :=
  Iff.rfl

/-- An `f`-quasi-perfect complex has quasi-coherent cohomology. -/
theorem IsQuasiPerfect.dqc {f : Y ⟶ X} {E : D B S hS Y} (h : IsQuasiPerfect f E) : Dqc Y E :=
  h.1

/-- If `E` is `f`-quasi-perfect and `P ∈ Perf(Y)`, then `Rf_*(E ⊗^L P) ∈ Perf(X)`. -/
theorem IsQuasiPerfect.perf_push_tensorObj {f : Y ⟶ X} {E : D B S hS Y} (h : IsQuasiPerfect f E)
    {P : D B S hS Y} (hP : Perf Y P) : Perf X ((push f).obj (tensorObj E P)) :=
  h.2 P hP

/-- `f` is quasi-perfect if and only if `Rf_*P ∈ Perf(X)` for every `P ∈ Perf(Y)`. -/
theorem isQuasiPerfectHom_iff {f : Y ⟶ X} :
    IsQuasiPerfectHom f ↔ ∀ P : D B S hS Y, Perf Y P → Perf X ((push f).obj P) :=
  Iff.rfl

/-- If `f` is quasi-perfect and `P ∈ Perf(Y)`, then `Rf_*P ∈ Perf(X)`. -/
theorem IsQuasiPerfectHom.perf_push {f : Y ⟶ X} (h : IsQuasiPerfectHom f) {P : D B S hS Y}
    (hP : Perf Y P) : Perf X ((push f).obj P) :=
  h P hP

/-- `f` has finite tor-dimension if and only if the complexes `Lf^*M`, for `M` quasi-coherent, have
their cohomology in one interval. -/
theorem hasGlobalFiniteTorDimension_iff {f : Y ⟶ X} :
    HasGlobalFiniteTorDimension f ↔
      ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          ((pull f).obj ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2)
            0).obj M))) :=
  Iff.rfl

end DCAG.RelativelyPerfect
