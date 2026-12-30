/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FactorizationDescent
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatLocalBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FiniteFlatUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitTensor
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone

/-!
# Descent along a finite flat extension of the base

Let `R → R'` be a finite flat homomorphism of Noetherian local rings with `𝔪R' = 𝔪'`, and
`f : Y ⟶ Spec R` proper.  The projection `q : Y ×_R Spec R' ⟶ Y` is finite, and its unit has a left
inverse.  A morphism on `Y` factors through an object killed by `Rf_*` if its inverse image under
`q` factors through one killed by the direct image to `Spec R'`.

## Main results

* `DCAG.DirectImageLocalization.isSplitMono_structureUnit_fst`: the unit of `q` at the
  structure sheaf has a left inverse.
* `DCAG.DirectImageLocalization.exists_comp_eq_of_pull_fst`: the descent of a factorization.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, proof of Lemma 5.5.

## Tags

finite flat base change, derived direct image, descent
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.Examples.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [IsLocalRing R] [IsLocalRing R']
  [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Flat R R'] [Module.Finite R R']
  {T T' : BigFppfOver B S hS} {c : T' ⟶ T} {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (toScheme B S hS).obj T' ≅ Spec (.of R')} {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ yonedaSpace B S hS T}

omit [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
  [Module.Flat R R'] in
/-- The morphism `Spec R' ⟶ Spec R` is finite if `R'` is a finite `R`-module. -/
theorem isFinite_toScheme_map (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    IsFinite ((toScheme B S hS).map c) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have h : (toScheme B S hS).map c =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ e.inv := by
    rw [← Category.assoc, ← hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

omit [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
  [Module.Flat R R'] in
/-- The morphism `Spec R' ⟶ Spec R` is proper if `R'` is a finite `R`-module. -/
theorem isProperHom_representedSpaceMap (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    IsProperHom (representedSpaceMap B S hS c) :=
  have := isFinite_toScheme_map hc
  isProper_yoneda_map B S hS c inferInstance

omit [IsNoetherianRing R'] in
/-- If `R'` is finite and flat over `R` with `𝔪R' = 𝔪'`, then the unit of the projection
`Y ×_R Spec R' ⟶ Y` at the structure sheaf has a left inverse. -/
theorem isSplitMono_structureUnit_fst (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    IsSplitMono (structureUnit (pullback.fst f (representedSpaceMap B S hS c))) := by
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  have : IsAffine ((toScheme B S hS).obj T') := .of_isIso e'.hom
  have : IsLocallyNoetherian ((toScheme B S hS).obj T) :=
    isLocallyNoetherian_of_isOpenImmersion e.hom
  have := isFinite_toScheme_map hc
  have := isLocalHom_algebraMap_of_map_maximalIdeal_eq hR
  have : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 ‹_›)
  have h : (toScheme B S hS).map c =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ e.inv := by
    rw [← Category.assoc, ← hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  have : Flat ((toScheme B S hS).map c) := h ▸ inferInstance
  have : Surjective ((toScheme B S hS).map c) := h ▸ inferInstance
  have h₁ : IsSplitMono (structureUnit (representedSpaceMap B S _ c)) :=
    isSplitMono_structureUnit_of_finite_of_faithfullyFlat c
  have hp := isProperHom_representedSpaceMap hc
  have h₂ := isIso_smallEtaleDerivedBaseChangeMap_of_isFlat
    (IsPullback.of_hasPullback f (representedSpaceMap B S _ c)).flip (isQuasiCompact_of_isProper hp)
    (isQuasiSeparated_of_isProper hp) (isFlatHom_representedSpaceMap hc) _ (Dqc_structureObj _)
  rw [(Iso.eq_inv_comp _).2 (structureUnit_baseChange (f := representedSpaceMap B S _ c) (g := f)
    pullback.condition.symm).symm]
  infer_instance

/-- Let `R'` be finite and flat over `R` with `𝔪R' = 𝔪'`, and `q : Y ×_R Spec R' ⟶ Y` and
`p : Y ×_R Spec R' ⟶ Spec R'` the projections.  If `Lq^*α`, for a morphism `α` of bounded coherent
objects supported over the closed point, factors through such an object killed by `Rp_*`, then `α`
factors through one killed by `Rf_*`. -/
theorem exists_comp_eq_of_pull_fst (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    {x : Pts (yonedaSpace B S hS T)} {x' : Pts (yonedaSpace B S hS T')}
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' {x})).FullSubcategory} (α : E ⟶ F)
    {C : D B S hS (pullback f (representedSpaceMap B S hS c))}
    (hC : DbCohSupported _ (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'}) C)
    (hC₀ : IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj C))
    {γ : (pull (pullback.fst f (representedSpaceMap B S hS c))).obj E.obj ⟶ C}
    {β : C ⟶ (pull (pullback.fst f (representedSpaceMap B S hS c))).obj F.obj}
    (h : γ ≫ β = (pull (pullback.fst f (representedSpaceMap B S hS c))).map α.hom) :
    ∃ (K : _) (_ : supportedKernel f {x} K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α := by
  have hq : IsProperHom (pullback.fst f (representedSpaceMap B S hS c)) :=
    BaseChange.isProperHom_fst (isProperHom_representedSpaceMap hc)
  have := isSplitMono_unit_app _ (isQuasiCompact_of_isProper hq) (isQuasiSeparated_of_isProper hq)
    (isSplitMono_structureUnit_fst (f := f) hc hR) F.property.1.1.2
  rw [(isProperHom_snd_and_preimage_eq hc hR hf hx hx').2.2] at hC
  exact exists_comp_eq_of_pull hY hx hq pullback.condition α hC hC₀ h

end DCAG.DirectImageLocalization
