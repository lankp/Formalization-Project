/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect

/-!
# Relatively perfect complexes are relatively quasi-perfect and bounded

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`), **Proposition 6.2**
(`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces
and `E ∈ D^-_coh(Y)`.  Then `E` is `f`-perfect iff it is `f`-quasi-perfect, and in that case `E` has
bounded cohomology.  Moreover, if `f : Y ⟶ X` is any morphism of quasi-compact quasi-separated
algebraic spaces and `E ∈ D_qc(Y)` is pseudo-coherent, bounded above and `f`-quasi-perfect, then `E`
is `f`-perfect.  Both parts are proved in
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Properness/Converse.lean`
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, `isRelativelyPerfect_of_isQuasiPerfect`).

## Main results

* `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect`: **`f`-perfect ⇒
  `f`-quasi-perfect, and then `E` is bounded** (`E ∈ D^b_coh(Y)`): `E ∈ D^-_coh(Y)` is
  pseudo-coherent, a pseudo-coherent `f`-perfect complex is `f`-quasi-perfect
  (`isQuasiPerfect_of_isRelativelyPerfect`), and an `f`-perfect object is bounded, as one sees with
  `A = 𝒪_X` in the definition.
* `isPseudoCoherent_of_dminusCoh`: on a Noetherian space every object of `D^-_coh` is
  pseudo-coherent ([Stacks, Tag 08IK]).

## Implementation notes

### The converse

**`f`-quasi-perfect ⇒ `f`-perfect** is proved in
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Properness/Converse.lean`:
the last claim (`isRelativelyPerfect_of_isQuasiPerfect`) and its special case
`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`; the first part is
`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`.

`E ∈ D^-_coh(Y)` is `DminusCoh Y E` (bounded above, all cohomology sheaves quasi-coherent and
coherent); "bounded cohomology" is `DbCoh Y E` (`D^b_qc` and pseudo-coherent), which on a Noetherian
space is `D^b_coh` (Stacks 08IK, `dbCoh_iff_of_isNoetherian`).

## References

* [GL26] Proposition 6.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 08IK**: on a Noetherian algebraic space every object of `D^-_coh` is
pseudo-coherent. -/
theorem isPseudoCoherent_of_dminusCoh
    {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace Y)
    {E : D B S hS Y} (hE : DminusCoh Y E) : AlgebraicSpace.IsPseudoCoherent Y E :=
  (Space.isPseudoCoherent_iff_isCoherent_homology Y hY
    ⟨E, dqc_of_dminusCoh hE⟩).2
    ⟨hE.1, fun i ↦
      { toIsQuasicoherentOnSite := (hE.2 i).1, toIsCoherentOnSite := (hE.2 i).2 }⟩

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), **forward implication and boundedness**: for a
proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and an
`f`-perfect `E ∈ D^-_coh(Y)`, `E` is `f`-quasi-perfect and has bounded cohomology
(`E ∈ D^b_coh(Y)`). -/
theorem isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) {E : D B S hS Y} (hE : DminusCoh Y E)
    (hrp : RelativelyPerfect.IsRelativelyPerfect f E) : IsQuasiPerfect f E ∧ DbCoh Y E := by
  have hpc := isPseudoCoherent_of_dminusCoh hY hE
  exact ⟨isQuasiPerfect_of_isRelativelyPerfect
      f hX hY hf hpc hrp,
    dbqc_of_isRelativelyPerfect f hrp, hpc⟩

end DCAG.BaseChange
