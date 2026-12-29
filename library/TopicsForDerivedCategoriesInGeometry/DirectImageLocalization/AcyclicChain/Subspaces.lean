/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AffineBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.ClosedSubspace
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Product

/-!
# The closed subspaces of an acyclic chain of ideals

Let `(R, 𝔪)` be a local ring, `f : Y ⟶ Spec R` a proper morphism of algebraic spaces with
`𝒪 ≅ Rf_*𝒪_Y`, and `𝒪_Y = I₀ ⊋ I₁ ⊇ I₂ ⊇ ⋯` an acyclic chain of ideals.  Let `h : Z ⟶ Y` be the
closed immersion with ideal `Iⱼ`, where `j ≥ 1`, and let `J` be the kernel of `R ⟶ Γ(Z, 𝒪_Z)`.  Then
`𝔪ʲ ⊆ J`, with `J = 𝔪` for `j = 1`, and the morphism `p : Z ⟶ Spec (R / J)` induced by `f` satisfies
`𝒪 ≅ Rp_*𝒪_Z`.

## Main results

* `DCAG.DirectImageLocalization.IsAcyclicChain.exists_kernelIdealSheaf_eq`
* `DCAG.DirectImageLocalization.IsAcyclicChain.pow_le_ker`,
  `DCAG.DirectImageLocalization.IsAcyclicChain.ker_eq_maximalIdeal`
* `DCAG.DirectImageLocalization.IsAcyclicChain.isStructureUnitIso`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 7.4.

## Tags

acyclic chain of ideals, closed subspace, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.IntegralTransform

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y Z : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] {f : Y ⟶ Affine.space U}
  {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}

/-- If `χ = ψ ∘ φ` for ring maps with `φ` and `χ` surjective and `ker φ = ker χ`, then `ψ` is
bijective. -/
private theorem bijective_of_apply_eq {R R' T : Type*} [Ring R] [Ring R'] [Ring T] {φ : R →+* R'}
    {ψ : R' →+* T} {χ : R →+* T} (hφ : Function.Surjective φ) (h : ∀ a, χ a = ψ (φ a))
    (hk : RingHom.ker φ = RingHom.ker χ) (hχ : Function.Surjective χ) : Function.Bijective ψ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hφ b
    exact hk.ge ((h a).trans hb)
  · obtain ⟨a, ha⟩ := hχ y
    exact ⟨_, (h a).symm.trans ha⟩

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] [IsAffine ((toScheme B S hS).obj U)] in
/-- If `g : Z ⟶ Spec R` factors as `p` followed by `c : Spec R' ⟶ Spec R`, then `R ⟶ Γ(Z, 𝒪_Z)`
factors through `R'`. -/
theorem globalFunctionsOfMap_apply_eq {U' : BigFppfOver B S hS} {c : U' ⟶ U}
    {p : Z ⟶ Affine.space U'} {g : Z ⟶ Affine.space U} (hpc : p ≫ schemeSpaceMap c = g)
    (a : Γ((toScheme B S hS).obj U, ⊤)) :
    globalFunctionsOfMap g a =
      globalFunctionsOfMap p (((toScheme B S hS).map c).appTop.hom a) := by
  subst hpc
  exact pullbackToGlobalFunctions_comp_schemeSpaceMap B S hS _ p c a

namespace IsAcyclicChain

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Every ideal of an acyclic chain is the ideal of a closed immersion. -/
theorem exists_kernelIdealSheaf_eq (hI : IsAcyclicChain f I) (j : ℕ) :
    ∃ (Z : AlgebraicSpaces B S hS) (h : Z ⟶ Y), IsClosedImmersion B S hS h.hom ∧
      kernelIdealSheaf B S hS h = I j := by
  obtain ⟨C, hC⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS Y (I j)
    (hI.isQuasicoherentOnSite j)
  exact ⟨⟨C.1.toFunctor, C.2.1⟩, ObjectProperty.homMk C.1.ι, C.2.2, hC⟩

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Condition (a) gives `𝔪ʲ 𝒪_Y ⊆ Iⱼ`. -/
theorem baseIdealSheaf_pow_le (hI : IsAcyclicChain f I) (j : ℕ) :
    baseIdealSheaf f (maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ j) ≤ I j := by
  induction j with
  | zero => exact le_top.trans hI.zero.ge
  | succ j ih =>
    refine ((congrArg (baseIdealSheaf f) (pow_succ' _ j)).trans
      (baseIdealSheaf_mul _ _ _)).le.trans ?_
    exact (DCAG.Sites.idealSmul_mono_right _ ih).trans (hI.smul_le j)

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Let `h : Z ⟶ Y` have the ideal `Iⱼ`.  The ring map `R ⟶ Γ(Z, 𝒪_Z)` maps `𝔪ʲ` to zero. -/
theorem pow_le_ker (hI : IsAcyclicChain f I) {j : ℕ} {h : Z ⟶ Y}
    (hh : kernelIdealSheaf B S hS h = I j) :
    maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ j ≤ RingHom.ker (globalFunctionsOfMap (h ≫ f)) :=
  (baseIdealSheaf_le_kernelIdealSheaf_iff f h rfl _).1 ((hI.baseIdealSheaf_pow_le j).trans hh.ge)

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Let `h : Z ⟶ Y` have the ideal `Iⱼ` with `j ≥ 1`.  The kernel of `R ⟶ Γ(Z, 𝒪_Z)` lies in
`𝔪`. -/
theorem ker_le_maximalIdeal (hI : IsAcyclicChain f I) {j : ℕ} (hj : 1 ≤ j) {h : Z ⟶ Y}
    (hh : kernelIdealSheaf B S hS h = I j) :
    RingHom.ker (globalFunctionsOfMap (h ≫ f)) ≤
      maximalIdeal Γ((toScheme B S hS).obj U, ⊤) := by
  refine le_maximalIdeal (R := Γ((toScheme B S hS).obj U, ⊤))
    fun ht ↦ hI.one_ne_top (top_le_iff.1 ?_)
  have h₁ := (baseIdealSheaf_le_kernelIdealSheaf_iff f h rfl ⊤).2 ht.ge
  exact (baseIdealSheaf_top f).ge.trans (h₁.trans (hh.le.trans (hI.antitone hj)))

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Let `h : Z ⟶ Y` have the ideal `I₁`.  The kernel of `R ⟶ Γ(Z, 𝒪_Z)` is `𝔪`. -/
theorem ker_eq_maximalIdeal (hI : IsAcyclicChain f I) {h : Z ⟶ Y}
    (hh : kernelIdealSheaf B S hS h = I 1) :
    RingHom.ker (globalFunctionsOfMap (h ≫ f)) = maximalIdeal Γ((toScheme B S hS).obj U, ⊤) :=
  le_antisymm (hI.ker_le_maximalIdeal le_rfl hh) ((pow_one _).ge.trans (hI.pow_le_ker hh))

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Condition (b) for the ideal of a closed immersion. -/
private theorem subsingleton_hom_shift_of_eq (hI : IsAcyclicChain f I) {j : ℕ} (hj : 1 ≤ j)
    {K : (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule} (hK : K = I j) (i : ℤ)
    (hi : 0 < i) : Subsingleton (structureObj Y ⟶ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj K.toSheafOfModules)⟦i⟧) := by
  subst hK
  exact hI.subsingleton_hom_shift j hj i hi

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] [IsAffine ((toScheme B S hS).obj U)] in
/-- With the notation of `isStructureUnitIso`, the ring map `R' ⟶ Γ(Z, 𝒪_Z)` is bijective. -/
private theorem bijective_globalFunctionsOfMap_of_comp {U' : BigFppfOver B S hS} {c : U' ⟶ U}
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom) {p : Z ⟶ Affine.space U'}
    {g : Z ⟶ Affine.space U} (hpc : p ≫ schemeSpaceMap c = g)
    (hk : RingHom.ker ((toScheme B S hS).map c).appTop.hom = RingHom.ker (globalFunctionsOfMap g))
    (hg : Function.Surjective (globalFunctionsOfMap g)) :
    Function.Bijective (globalFunctionsOfMap p) :=
  bijective_of_apply_eq hs (globalFunctionsOfMap_apply_eq hpc) hk hg

/-- Let `h : Z ⟶ Y` be the closed immersion with ideal `Iⱼ`, where `j ≥ 1`, and let `J` be the
kernel of `R ⟶ Γ(Z, 𝒪_Z)`.  If `f ∘ h` factors as a proper morphism `p : Z ⟶ Spec R'` followed by
the closed immersion `c : Spec R' ⟶ Spec R` with ideal `J`, then `𝒪 ≅ Rp_*𝒪_Z`. -/
theorem isStructureUnitIso (hI : IsAcyclicChain f I) (hf : IsProperHom f)
    (hu : IsStructureUnitIso f) {j : ℕ} (hj : 1 ≤ j) {h : Z ⟶ Y}
    (hc : IsClosedImmersion B S hS h.hom) (hh : kernelIdealSheaf B S hS h = I j)
    {U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U')] {c : U' ⟶ U}
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom)
    (hk : RingHom.ker ((toScheme B S hS).map c).appTop.hom =
      RingHom.ker (globalFunctionsOfMap (h ≫ f)))
    {p : Z ⟶ Affine.space U'} (hp : IsProperHom p) (hpc : p ≫ schemeSpaceMap c = h ≫ f) :
    IsStructureUnitIso p := by
  have hb := (isStructureUnitIso_iff_bijective_globalFunctionsOfMap f hf).1 hu
  have hK := subsingleton_hom_shift_of_eq hI hj hh
  exact (isStructureUnitIso_iff_bijective_globalFunctionsOfMap p hp).2
    ⟨bijective_globalFunctionsOfMap_of_comp hs hpc hk
      (surjective_globalFunctionsOfMap_comp f hb.1.2 h hc (hK 1 one_pos)),
    fun i hi ↦ subsingleton_structureObj_hom_shift h hc i (hb.2 i hi) (hK (i + 1) (by lia))⟩

end IsAcyclicChain

end DCAG.DirectImageLocalization
