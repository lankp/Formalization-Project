/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus
public import SchemeTheory.Descent.SchemeProperty.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.CuspidalCubic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Locus
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.ZeroKernel

/-!
# The singular Fourier–Mukai locus of the zero kernel

Let `X` be a Noetherian algebraic space.  For the zero kernel on `X ×_X X` the locus `FM_sg(0)` is
the regular locus of `X`.  For the cuspidal cubic it is neither empty nor everything.

## Main results

* `DCAG.Examples.isRegularSpace_localSpace_iff`: the local ring of an étale germ of `(X, p)`
  is regular if and only if `X` is regular at `p`.
* `DCAG.Examples.equivalenceLocus_id_eq_regularLocus`: `FM_sg(0) = reg(X)`.
* `DCAG.Examples.equivalenceLocus_cuspObject_nonempty_and_ne_univ`: the example.

### Hypotheses shown to hold together

* [Lan26g, Theorems 1.5 and 6.1, Propositions 1.8 and 6.4]: a quasi-excellent space and a kernel
  relatively perfect over both factors whose locus is neither empty nor everything.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open scoped ZeroObject
open DCAG.RelativelyPerfect

namespace DCAG.Examples

open SingularityCategory AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- The spectrum `Spec 𝒪_{U,u}` of an étale germ `(U, u)` of `(X, p)` is regular if and only if `X`
is regular at `p`. -/
theorem isRegularSpace_localSpace_iff (hX : IsNoetherianSpace X) {p : Pts X}
    (s : EtaleGerm X p) : IsRegularSpace s.localSpace ↔ p ∈ AlgebraicSpace.regularLocus X := by
  have := s.isLocallyNoetherian hX
  have hp : p ∈ AlgebraicSpace.regularLocus X ↔
      ptsMap s.hom ((pointsEquivScheme B S hS s.U).symm s.point) ∈ AlgebraicSpace.regularLocus
        X := by
    rw [s.ptsMap_point]
  have h₁ : IsRegularSpace s.localSpace ↔
      IsRegular (Spec (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)) :=
    isRegularSpace_yonedaSpace_iff _
  have : IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point) :=
    inferInstance
  refine (h₁.trans ((isRegular_spec_iff
    (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)).trans
      ((IsLocalRing.isRegularRing_tfae (R := ((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk
        s.point)).out 1 3).symm)).trans (Iff.trans ?_
    ((ptsMap_mem_regularLocus_iff s.hom s.isEtale_hom _).symm.trans hp.symm))
  have h₂ : schemePointsHomeomorph B S hS s.U ((pointsEquivScheme B S hS s.U).symm s.point) =
      s.point := (pointsEquivScheme B S hS s.U).apply_symm_apply s.point
  rw [mem_regularLocus_yonedaSpace_iff, h₂]
  exact Set.mem_ofPred_eq.symm.to_iff

/-- Let `X` be a Noetherian algebraic space.  The zero kernel on `X ×_X X` defines the zero functor,
and `FM_sg(0)` is the regular locus of `X`. -/
theorem equivalenceLocus_id_eq_regularLocus (hX : IsNoetherianSpace X)
    (hf : IsProperHom (𝟙 X)) (hfl : IsFlatHom (𝟙 X)) {K : D B S hS (pullback (𝟙 X) (𝟙 X))}
    (h₀ : IsZero K) : equivalenceLocus (𝟙 X) (𝟙 X) K = AlgebraicSpace.regularLocus X := by
  have hK := dbCoh_of_isZero h₀
  have h₁ : IsRelPerfOverFst (𝟙 X) (𝟙 X) K := isRelativelyPerfect_of_isZero _ h₀
  have h₂ : IsRelPerfOverSnd (𝟙 X) (𝟙 X) K := isRelativelyPerfect_of_isZero _ h₀
  ext p
  have key (s : EtaleGerm X p) :
      (germTransformSg (𝟙 X) (𝟙 X) hX hf hfl hf hfl hK h₁ h₂ s).IsEquivalence ↔
        p ∈ AlgebraicSpace.regularLocus X := by
    refine (isEquivalence_fibreTransformSg_iff_of_isZero _ _ _ _ _ _ _ _ _ _ _ _ _ h₀).trans
      ((and_self_iff).trans (Iff.trans ?_ (isRegularSpace_localSpace_iff hX s)))
    have : IsIso (pullback.snd (𝟙 X) s.localHom) := inferInstance
    exact (exists_atlas_iff_of_representable B S hS _ IsRegular (stalkObject s.U s.point)
      ((ObjectProperty.ι _).mapIso (asIso (pullback.snd (𝟙 X) s.localHom)))).trans
        (isRegularSpace_yonedaSpace_iff _).symm
  obtain ⟨s₀⟩ := EtaleGerm.nonempty X p
  rw [mem_equivalenceLocus_iff (𝟙 X) (𝟙 X) hX hf hfl hf hfl hK h₁ h₂]
  exact ⟨fun ⟨s, h⟩ ↦ (key s).1 h, fun h ↦ ⟨s₀, (key s₀).2 h⟩⟩

/-- For the zero kernel over the cuspidal cubic `X = Spec k[t², t³]`, the locus `FM_sg(0)` is
neither empty nor everything. -/
theorem equivalenceLocus_cuspObject_nonempty_and_ne_univ {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
    (hX : IsNoetherianSpace (yonedaSpace B S hS (cuspObject hS hk σ)))
    (hf : IsProperHom (𝟙 (yonedaSpace B S hS (cuspObject hS hk σ))))
    (hfl : IsFlatHom (𝟙 (yonedaSpace B S hS (cuspObject hS hk σ)))) :
    let f := 𝟙 (yonedaSpace B S hS (cuspObject hS hk σ))
    let L := equivalenceLocus f f (0 : D B S hS (pullback f f))
    L.Nonempty ∧ L ≠ Set.univ := by
  intro f L
  rw [show L = _ from equivalenceLocus_id_eq_regularLocus hX hf hfl (isZero_zero _)]
  exact regularLocus_cuspObject_nonempty_and_ne_univ hk σ

end DCAG.Examples
