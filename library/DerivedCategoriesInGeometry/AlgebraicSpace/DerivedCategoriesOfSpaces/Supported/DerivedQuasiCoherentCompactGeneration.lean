/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.SchemeCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorRevisited
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling

/-!
# Compact generation of `D_qc(X)` for a scheme, at any model of the derived category

The case `Z = X` of [GL26, Example 2.2] for a quasi-compact quasi-separated scheme `X`:
`D_qc(X)^c = Perf(X)`, and `Perf(X)` has a classical generator.  The derived category of
`𝒪_X`-modules is a localization, unique only up to equivalence; the statement holds at every choice
of it.  It is the statement for `D_{qc,Z}(X)`,
`DCAG.AlgebraicSpace.quasiCoherentSupported_compactlyGenerated`, at `Z = X`, where the
condition on the supports is empty.

## Main results

* `DCAG.AlgebraicSpace.quasiCoherentSupported_univ`: `D_{qc,X}(X) = D_qc(X)`.
* `DCAG.AlgebraicSpace.derivedQuasiCoherent_compactlyGenerated`:
  **[GL26, Example 2.2]** for `Z = X`, at an arbitrary model of the derived category.

## Implementation notes

`D_qc(X)` is the full subcategory on AxiomMath's `DCAG.Duality.derivedQuasiCoherent`, whose model
of the derived category is its instance argument.  AxiomMath's perfectness
`AlgebraicGeometry.RingedSpace.IsPerfect` takes the model for the modules over
`StrictlyPerfect.structureSheafOfRings`, the structure sheaf of the ringed space of `X`; these are
the modules over `X.ringCatSheaf` by definition, and a local instance passes the model on, with
AxiomMath's `DCAG.DerivedQCoh.hasDerivedCategoryOxMod` as its value.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry DCAG.WeakApproximability
open DCAG.Duality

namespace DCAG.AlgebraicSpace

universe w u

variable (X : Scheme.{u}) [h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]

/-- The model of the derived category of the modules over a scheme, as a model for the modules over
its ringed space. -/
local instance instHasDerivedCategoryOXMod :
    HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) :=
  DCAG.DerivedQCoh.hasDerivedCategoryOxMod X h

/-- Every object of `D_QCoh(𝒪_X)` is supported on `X`: `D_{QCoh,X}(𝒪_X) = D_QCoh(𝒪_X)`. -/
theorem quasiCoherentSupported_univ :
    quasiCoherentSupported X Set.univ = derivedQuasiCoherent X :=
  inf_eq_left.2 fun _ _ _ _ hx ↦ absurd trivial hx

/-- **[GL26, Example 2.2]** for `Z = X`, at an arbitrary model of the derived category: for a
quasi-compact quasi-separated scheme `X`, the category `D_qc(X) = D_QCoh(𝒪_X)` has small direct
sums, a single compact generator which is perfect and whose thick envelope is the subcategory of
compact objects, and its compact objects are exactly the perfect ones: `D_qc(X)^c = Perf(X)`, and
`Perf(X)` has a classical generator.  It is `quasiCoherentSupported_compactlyGenerated` for
`Z = X`; perfectness is AxiomMath's `AlgebraicGeometry.RingedSpace.IsPerfect`
([Stacks, Tag 08CM]) at the model in force, which is the perfectness of that theorem
(`AlgebraicGeometry.RingedSpace.isPerfect_iff_perfectComplexes_isPerfect`).

The last clause, compact if and only if perfect, is [Stacks, Tag 09M1]; AxiomMath has it at every
model for `X.Modules` (`DCAG.Duality.isCompactObject_iff_isPerfect`).  It is about the objects of
`D_qc(X)`, and every perfect object of `D(𝒪_X)` is one, by AxiomMath's
`DCAG.DerivedQCoh.AnyModel.isDQCoh_of_isPerfect`. -/
theorem derivedQuasiCoherent_compactlyGenerated [CompactSpace X] [QuasiSeparatedSpace X] :
    HasCoproducts.{u} (derivedQuasiCoherent X).FullSubcategory ∧
      (∃ P : (derivedQuasiCoherent X).FullSubcategory,
        RingedSpace.IsPerfect (X := X.toRingedSpace) P.obj ∧
          IsCompactObject.{u} P ∧ IsZeroDetecting P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := (derivedQuasiCoherent X).FullSubcategory)) ∧
      ∀ E : (derivedQuasiCoherent X).FullSubcategory, IsCompactObject.{u} E ↔
        RingedSpace.IsPerfect (X := X.toRingedSpace) E.obj := by
  have hQ := quasiCoherentSupported_univ X
  -- the statement depends only on the triangulated subcategory `D_qc(X)`
  generalize_proofs
  generalize derivedQuasiCoherent X = Q at *
  subst hQ
  exact quasiCoherentSupported_compactlyGenerated X Set.univ isClosed_univ (by simp)

end DCAG.AlgebraicSpace
