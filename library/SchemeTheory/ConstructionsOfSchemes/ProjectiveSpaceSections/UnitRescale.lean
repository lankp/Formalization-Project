/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/UnitRescale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.FromGlobalSections

/-!
# Rescaling the ring homomorphism which defines a morphism to `Proj`

The morphism `X ⟶ Proj 𝒜` defined by a ring homomorphism `f : A →+* Γ(X, ⊤)` does not change if `f`
is multiplied on `𝒜 d` by `u ^ d`, for a unit `u` of `Γ(X, ⊤)` [Stacks, Tag 01N8].

## Main results

* `fromOfGlobalSections_congr_unit`: if `u` is a unit of `Γ(X, ⊤)` and `f' a = u ^ d * f a` for all
  `a ∈ 𝒜 d`, then `f` and `f'` define the same morphism `X ⟶ Proj 𝒜`.
* `isoOfEq_hom_comp_toBasicOpenOfGlobalSections`: if `f' a = u ^ d * f a` for all `a ∈ 𝒜 d`, then
  `f` and `f'` define the same morphism to `D₊(r)`.
* `Away_lift_comp_map_comp_algebraMap`: if `f' a = u ^ d * f a` for all `a ∈ 𝒜 d`, then `f` and `f'`
  induce the same homomorphism from `Away 𝒜 r` to `Γ(X, ⊤)[1/f r]`.
* `isoOfEq_hom_comp_toSpecΓ_restrict_basicOpenIsoSpecAway_hom`: for two functions `x` and `x'` with
  the same nonvanishing locus, the morphisms from it to `Spec Γ(X, ⊤)[1/x]` and to `Spec Γ(X,
  ⊤)[1/x']` correspond under the homomorphism `Γ(X, ⊤)[1/x'] ⟶ Γ(X, ⊤)[1/x]`.
* `basicOpen_unit_mul`: multiplying a global function by a unit does not change its nonvanishing
  locus.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public section

universe u

open CategoryTheory Limits HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {X : Scheme.{u}}

/-- Multiplying a global function by a unit does not change its nonvanishing locus. -/
theorem basicOpen_unit_mul (x : Γ(X, ⊤)) (u : Γ(X, ⊤)ˣ) :
    X.basicOpen ((u : Γ(X, ⊤)) * x) = X.basicOpen x := by
  rw [Scheme.basicOpen_mul, X.basicOpen_of_isUnit u.isUnit, top_inf_eq]

/-- For two functions `x` and `x'` with the same nonvanishing locus, the morphisms from it to `Spec
Γ(X, ⊤)[1/x]` and to `Spec Γ(X, ⊤)[1/x']` correspond under the homomorphism `Γ(X, ⊤)[1/x'] ⟶ Γ(X,
⊤)[1/x]`. -/
@[reassoc]
theorem isoOfEq_hom_comp_toSpecΓ_restrict_basicOpenIsoSpecAway_hom (x x' : Γ(X, ⊤))
    (hb : X.basicOpen x = X.basicOpen x')
    (hu : IsUnit (algebraMap Γ(X, ⊤) (Localization.Away x) x')) :
    (X.isoOfEq hb).hom ≫
      X.homOfLE (X.toSpecΓ_preimage_basicOpen x').ge ≫
        (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen x') ≫ (basicOpenIsoSpecAway x').hom =
      (X.homOfLE (X.toSpecΓ_preimage_basicOpen x).ge ≫
          (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen x) ≫ (basicOpenIsoSpecAway x).hom) ≫
        Spec.map (CommRingCat.ofHom
          (IsLocalization.Away.lift (S := Localization.Away x') x' hu)) := by
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x'))))]
  simp only [Category.assoc]
  rw [homOfLE_toSpecΓ_restrict_basicOpenIsoSpecAway_hom_SpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp,
    homOfLE_toSpecΓ_restrict_basicOpenIsoSpecAway_hom_SpecMap, Scheme.isoOfEq_hom_ι_assoc]

section Graded

variable {σ : Type*} {A : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- If `f' a = u ^ d * f a` for all `a ∈ 𝒜 d`, then `f` and `f'` induce the same homomorphism from
`Away 𝒜 r` to `Γ(X, ⊤)[1/f r]`. -/
theorem Away_lift_comp_map_comp_algebraMap (f f' : A →+* Γ(X, ⊤)) (u : Γ(X, ⊤)ˣ)
    (hff' : ∀ (d : ℕ), ∀ a ∈ 𝒜 d, f' a = (u : Γ(X, ⊤)) ^ d * f a)
    {r : A} {n : ℕ} (hr : r ∈ 𝒜 n)
    (hu : IsUnit (algebraMap Γ(X, ⊤) (Localization.Away (f r)) (f' r))) :
    (IsLocalization.Away.lift (S := Localization.Away (f' r)) (f' r) hu).comp
        ((IsLocalization.map (M := .powers r) (T := .powers (f' r))
            (Localization.Away (f' r)) f'
            (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (Away 𝒜 r) (Localization.Away r))) =
      (IsLocalization.map (M := .powers r) (T := .powers (f r))
          (Localization.Away (f r)) f
          (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
        (algebraMap (Away 𝒜 r) (Localization.Away r)) := by
  ext z
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hr z
  simp only [RingHom.coe_comp, Function.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', map_pow]
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  have hfa : f' a = (u : Γ(X, ⊤)) ^ (m * n) * f a := by
    simpa only [smul_eq_mul] using hff' (m • n) a ha
  have hfr : f' r ^ m = (u : Γ(X, ⊤)) ^ (m * n) * f r ^ m := by
    rw [hff' n r hr, mul_pow, ← pow_mul, mul_comm n m]
  change (algebraMap Γ(X, ⊤) (Localization.Away (f r))) (f' a) =
    (algebraMap Γ(X, ⊤) (Localization.Away (f r))) (f' r ^ m) *
      IsLocalization.mk' (Localization.Away (f r)) (f a)
        (⟨f r ^ m, m, rfl⟩ : Submonoid.powers (f r))
  rw [hfa, hfr, map_mul, map_mul, mul_assoc]
  exact congrArg
    ((algebraMap Γ(X, ⊤) (Localization.Away (f r))) ((u : Γ(X, ⊤)) ^ (m * n)) * ·)
    (IsLocalization.mk'_spec' (Localization.Away (f r)) (f a)
      (⟨f r ^ m, m, rfl⟩ : Submonoid.powers (f r))).symm

/-- If `f' a = u ^ d * f a` for all `a ∈ 𝒜 d`, then `f` and `f'` define the same morphism to
`D₊(r)`. -/
@[reassoc]
theorem isoOfEq_hom_comp_toBasicOpenOfGlobalSections (f f' : A →+* Γ(X, ⊤)) (u : Γ(X, ⊤)ˣ)
    (hff' : ∀ (d : ℕ), ∀ a ∈ 𝒜 d, f' a = (u : Γ(X, ⊤)) ^ d * f a)
    {r : A} {n : ℕ} (hn : 0 < n) (hr : r ∈ 𝒜 n)
    (hb : X.basicOpen (f r) = X.basicOpen (f' r))
    (hu : IsUnit (algebraMap Γ(X, ⊤) (Localization.Away (f r)) (f' r))) :
    (X.isoOfEq hb).hom ≫ toBasicOpenOfGlobalSections 𝒜 f' rfl hn hr =
      toBasicOpenOfGlobalSections 𝒜 f rfl hn hr := by
  rw [← cancel_mono (basicOpenIsoSpec 𝒜 r hr hn).hom]
  simp only [toBasicOpenOfGlobalSections, Scheme.isoOfEq_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [isoOfEq_hom_comp_toSpecΓ_restrict_basicOpenIsoSpecAway_hom_assoc (f r) (f' r) hb hu,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Away_lift_comp_map_comp_algebraMap 𝒜 f f' u hff' hr hu]

/-- If `u` is a unit of `Γ(X, ⊤)` and `f' a = u ^ d * f a` for all `a ∈ 𝒜 d`, then `f` and `f'`
define the same morphism `X ⟶ Proj 𝒜`. -/
theorem fromOfGlobalSections_congr_unit (f f' : A →+* Γ(X, ⊤)) (u : Γ(X, ⊤)ˣ)
    (hff' : ∀ (d : ℕ), ∀ a ∈ 𝒜 d, f' a = (u : Γ(X, ⊤)) ^ d * f a)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hf' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f' = ⊤) :
    fromOfGlobalSections 𝒜 f hf = fromOfGlobalSections 𝒜 f' hf' := by
  refine (openCoverOfMapIrrelevantEqTop 𝒜 f hf).hom_ext _ _ fun i ↦ ?_
  obtain ⟨n, r, hn, hr⟩ := i
  have hb : X.basicOpen (f r) = X.basicOpen (f' r) := by
    rw [hff' n r hr, ← Units.val_pow_eq_pow_val, basicOpen_unit_mul]
  have hu : IsUnit (algebraMap Γ(X, ⊤) (Localization.Away (f r)) (f' r)) := by
    rw [hff' n r hr, map_mul]
    exact ((algebraMap Γ(X, ⊤) (Localization.Away (f r))).isUnit_map
      (u.isUnit.pow n)).mul (IsLocalization.Away.algebraMap_isUnit (f r))
  change (X.basicOpen (f r)).ι ≫ fromOfGlobalSections 𝒜 f hf =
    (X.basicOpen (f r)).ι ≫ fromOfGlobalSections 𝒜 f' hf'
  rw [basicOpen_ι_comp_fromOfGlobalSections 𝒜 f hf hn hr, ← Scheme.isoOfEq_hom_ι X hb,
    Category.assoc, basicOpen_ι_comp_fromOfGlobalSections 𝒜 f' hf' hn hr,
    isoOfEq_hom_comp_toBasicOpenOfGlobalSections_assoc 𝒜 f f' u hff' hn hr hb hu]

end Graded

end AlgebraicGeometry.Proj

end
