/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.ClosedPoint

/-!
# The index of a proper algebraic space over a field, and isomorphisms

The index `d(P)` of a proper algebraic space `P` over a field depends only on the isomorphism class
of `P` over the field.  So the index of a fibre does not change under a base change along which the
residue field stays the same.

## Main results

* `DCAG.AlgebraicSpace.eulerIndex_comp_of_isIso`: invariance under isomorphisms.
* `DCAG.AlgebraicSpace.eulerIndex_pullback_snd_pullback_snd`: the fibre of a base change.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 3.7 and the
  proof of Lemma 11.4.

## Tags

Euler characteristic, index, fibre, base change
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {P P' : AlgebraicSpaces B S hS}

/-- The Euler characteristics on `P'` are Euler characteristics on `P`, for `P' ≅ P`. -/
private theorem eulerSubgroup_comp_le_of_isIso {f : P ⟶ fieldSpace hS hk σ} (hf : IsProperHom f)
    (e : P' ⟶ P) [IsIso e] : eulerSubgroup (e ≫ f) ≤ eulerSubgroup f := by
  have : IsIso e.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e))
  have he : IsAffineHom B S hS e.hom := isAffineHom_of_isIso e.hom
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨F, hF, rfl⟩
  have h : eulerChar f ((modulePushforward B S hS e).obj F) = eulerChar (e ≫ f) F := by
    simp only [eulerChar_eq_finsum]
    refine finsum_congr fun q ↦ congrArg _ (congrArg _ ?_)
    exact (nonempty_fieldCohomology_modulePushforward_iso (f := f) e he
      hF.toIsQuasicoherentOnSite q).some.toLinearEquiv.finrank_eq
  rw [← h]
  exact eulerChar_mem_eulerSubgroup f _ (isCoherent_modulePushforward_of_isClosedImmersion B S hS
    (isNoetherianSpace_of_isProperHom_fieldSpace hf).2.2 e
    (isClosedImmersion_of_isIso B S hS e.hom) _ hF)

/-- The index of a proper algebraic space `P` over a field is invariant under isomorphisms. -/
theorem eulerIndex_comp_of_isIso {f : P ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) (e : P' ⟶ P)
    [IsIso e] : eulerIndex (e ≫ f) = eulerIndex f := by
  refine congrArg AddSubgroup.index ((eulerSubgroup_comp_le_of_isIso hf e).antisymm ?_)
  have : IsIso e.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e))
  have h : IsProperHom (e ≫ f) := isProper_comp B S hS P'.2 P.2 (fieldSpace hS hk σ).2 _ _
    (isProper_of_isClosedImmersion B S hS P'.2 P.2 e.hom
      (isClosedImmersion_of_isIso B S hS e.hom)) hf
  simpa using eulerSubgroup_comp_le_of_isIso h (inv e)

/-- For a proper morphism `g : Y ⟶ X`, a morphism `c : X' ⟶ X` and a point `d : Spec k ⟶ X'`, the
fibre of `Y ×_X X' ⟶ X'` over `d` has the index of the fibre of `g` over `d ≫ c`. -/
theorem eulerIndex_pullback_snd_pullback_snd {X X' Y : AlgebraicSpaces B S hS} {g : Y ⟶ X}
    (hg : IsProperHom g) (c : X' ⟶ X) (d : fieldSpace hS hk σ ⟶ X') :
    eulerIndex (pullback.snd (pullback.snd g c) d) = eulerIndex (pullback.snd g (d ≫ c)) := by
  rw [← eulerIndex_comp_of_isIso (BaseChange.isProperHom_snd hg)
    (pullbackLeftPullbackSndIso g c d).hom, pullbackLeftPullbackSndIso_hom_snd]

end DCAG.AlgebraicSpace
