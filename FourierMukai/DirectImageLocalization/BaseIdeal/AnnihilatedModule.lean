/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.BaseIdeal.ScalarMultiplication
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionIdealQuotient

/-!
# Closed subspaces and ideals of an affine base

Let `p : Z ⟶ Spec A` be a morphism of algebraic spaces, let `j : V ⟶ Z` be a closed immersion with
ideal `𝓘` and let `I` be an ideal of `A` with `𝓘 · I 𝒪_Z = 0`.  The pullback of a morphism of
modules `M ⟶ F` with image in `I F` kills `𝓘 · p^*M`, so it factors through `j_* j^* p^*M`.

## Main results

* `FourierMukai.DirectImageLocalization.isIso_unit_associated`: a module annihilated by `J` is a
  direct image from `Spec (A / J)`.
* `FourierMukai.DirectImageLocalization.exists_unit_comp_eq_pull_associated_map`: the factorization.
* `FourierMukai.DirectImageLocalization.mul_eq_bot_of_idealSmul_eq_bot`: the product of `I` with an
  ideal that vanishes on `V`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 6.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 04CJ.

## Tags

closed immersion, ideal, quasi-coherent module
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W Z V : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS}

/-- Let `P` be a finite free module.  A linear map `P ⟶ F` with image in `I F` lies in
`I Hom(P, F)`. -/
private theorem mem_smul_top_of_range_le {R P F : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]
    [Module.Finite R P] [Module.Free R P] {I : Ideal R}
    {g : P →ₗ[R] F} (h : LinearMap.range g ≤ I • ⊤) : g ∈ I • (⊤ : Submodule R (P →ₗ[R] F)) := by
  let b := Module.Free.chooseBasis R P
  have hg : g = ∑ i, (LinearMap.smulRightₗ (b.coord i)) (g (b i)) :=
    b.ext fun j ↦ by simp [LinearMap.sum_apply, Finsupp.single_apply]
  rw [hg]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have := Submodule.mem_map_of_mem (f := LinearMap.smulRightₗ (R := R) (M := F) (b.coord i))
    (h ⟨b i, rfl⟩)
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- A morphism `ψ : M ⟶ N` kills `𝓘 M`, for the ideal `𝓘` of `j : V ⟶ Z`, if its composite with an
epimorphism `M' ⟶ M` kills `𝓘 M'`. -/
private theorem kerIdealSmul_le_ker_of_epi (j : V ⟶ Z)
    {M M' N : Space.Modules.{u, u} B S hS Z.1 Z.2}
    (q : M' ⟶ M) [Epi q] (ψ : M ⟶ N)
    (h : kerIdealSmul B S hS j M' ≤ SheafOfModules.Submodule.ker (q ≫ ψ)) :
    kerIdealSmul B S hS j M ≤ SheafOfModules.Submodule.ker ψ := by
  refine idealPowSubmodule_le _ 1 fun C a ha m ↦ ?_
  obtain ⟨T, hT, hsec⟩ := Stacks.SheafOfModules.EpiMono.exists_covering_of_epi q (V := C.unop) m
  change ψ.val.app C (a • m) = 0
  refine Stacks.eq_of_isSeparated _ hT fun A g hg ↦ ?_
  obtain ⟨t, ht⟩ := hsec g hg
  change ↑(M'.val.obj (op A)) at t
  have h1 := h (op A) (smul_mem_kerIdealSmul B S hS j
    ((SheafOfModules.kerIdeal (structureSharp B S hS j)).map_mem g.op
      ((Stacks.Sites.idealPow_one _).le C ha)) t)
  have hm : M.val.map g.op m = q.val.app (op A) t := ht.symm
  refine (PresheafOfModules.naturality_apply ψ.val g.op _).symm.trans
    ((congrArg (ψ.val.app (op A)) ?_).trans (h1.trans
      (map_zero (ConcreteCategory.hom (N.val.map g.op))).symm))
  refine (PresheafOfModules.map_smul M.val g.op a m).trans ?_
  rw [hm]
  exact ((q.val.app (op A)).hom.map_smul ((structureRingSheaf B S hS Z).obj.map g.op a) t).symm

/-- For a closed immersion `j : V ⟶ Z` with ideal `𝓘`, a morphism `M ⟶ N` that kills `𝓘 M` factors
through the unit `M ⟶ j_* j^* M` ([Stacks, Tag 04CJ]). -/
theorem exists_unit_comp_eq_of_kerIdealSmul_le_ker (j : V ⟶ Z) (hj : IsClosedImmersion B S hS j.hom)
    {M N : Space.Modules.{u, u} B S hS Z.1 Z.2} (ψ : M ⟶ N)
    (h : kerIdealSmul B S hS j M ≤ SheafOfModules.Submodule.ker ψ) :
    ∃ μ : (modulePushforward B S hS j).obj ((modulePullback B S hS j).obj M) ⟶ N,
      (modulePullbackAdjunction B S hS j).unit.app M ≫ μ = ψ := by
  refine ⟨(kerIdealSmulQuotientUnitIso B S hS j hj M).inv ≫
    cokernel.desc _ ψ ((submodule_ι_comp_eq_zero_iff B S hS Z.1 Z.2 _ ψ).2 h), ?_⟩
  rw [← cokernel_π_comp_kerIdealSmulQuotientUnitIso_hom B S hS j hj M, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact cokernel.π_desc _ _ _

/-- If the elements of `K` act as zero on `F`, then `F ⟶ F / K F` is an isomorphism. -/
private theorem isIso_idealQuotientπ {A : Type u} [CommRing A]
    (φ : A →+* ↥(Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)))
    (K : Ideal A) (F : Space.Modules.{u, u} B S hS W.1 W.2)
    (h : ∀ r ∈ K, Stacks.Cohomology.SiteModules.globalSmul _ (φ r) F = 0) :
    IsIso (idealQuotientπ φ F K) :=
  cokernel.π_of_zero (idealMultiple_hom_ext _ _ _ fun r hr ↦
    ((idealMultipleFactor_ι _ _ _ hr).trans (h r hr)).trans comp_zero.symm)

/-- If the elements of `K` act as zero on `F` and the ideal of `j` is contained in the one generated
by `K`, then the ideal of `j` annihilates `F`. -/
private theorem annihilatedByKerIdeal_of_le {A : Type u} [CommRing A]
    (φ : A →+* ↥(Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)))
    (K : Ideal A) (F : Space.Modules.{u, u} B S hS W.1 W.2) (j : V ⟶ W)
    (hj : kernelIdealSheaf B S hS j ≤ ringHomIdealSheaf W.1 W.2 φ K)
    (h : ∀ r ∈ K, Stacks.Cohomology.SiteModules.globalSmul _ (φ r) F = 0) :
    AnnihilatedByKerIdeal B S hS j F := by
  have hK : ∀ r ∈ K ^ 1, Stacks.Cohomology.SiteModules.globalSmul _ (φ r) F = 0 :=
    fun r hr ↦ h r ((pow_one K).le hr)
  have h0 := isIso_idealQuotientπ φ (K ^ 1) F hK
  have hm : Mono (idealQuotientπ φ F (K ^ 1)) := IsIso.mono_of_iso _
  have h1 : AnnihilatedByKerIdeal B S hS j (idealQuotient φ F (K ^ 1)) := fun C a ha m ↦
    ringHom_smul_idealQuotient_eq_zero F K 1 C.unop a ((congrArg (a ∈ ·)
      (pow_one (chartIdeal B S hS W (ringHomIdealSheaf W.1 W.2 φ K) C.unop))).mpr (hj C ha)) m
  exact annihilatedByKerIdeal_of_mono B S hS j (idealQuotientπ φ F (K ^ 1)) h1

variable [IsAffine ((toScheme B S hS).obj U)]

/-- If the ideal `J` of `A` annihilates the module `M`, then the unit
`M^~ ⟶ i_* i^* (M^~)` is an isomorphism for the closed immersion `i : Spec (A / J) ⟶ Spec A`
([Stacks, Tag 04CJ]). -/
theorem isIso_unit_associated (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) (h : ∀ r ∈ J, ∀ m : M, r • m = 0) :
    IsIso ((modulePullbackAdjunction B S hS (specQuotientHom J)).unit.app
      ((Affine.associated U).obj M)) := by
  have hi := isClosedImmersion_specQuotientHom J
  refine (essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit B S hS _ hi _).1
    ((essImage_modulePushforward_iff B S hS _ hi _).2 ?_)
  refine annihilatedByKerIdeal_of_le (globalFunctionsOfMap (𝟙 (schemeSpace U))) J _
    (specQuotientHom J) (kernelIdealSheaf_specQuotientHom J).le
      fun (r : Γ((toScheme B S hS).obj U, ⊤)) hr ↦ ?_
  have h0 : r • 𝟙 M = 0 := by
    ext m
    exact h r hr m
  exact (associated_map_smul_id M r).symm.trans ((congrArg _ h0).trans (Functor.map_zero _ _ _))

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- If `𝓘 · I 𝒪_Z = 0` for the ideal `𝓘` of `j`, then an element of `I` times a section of `𝓘` is
zero. -/
private theorem ringHomChartHom_mul_eq_zero (p : Z ⟶ schemeSpace U) (j : V ⟶ Z)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥)
    {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : r ∈ I) (C : SmallEtale B S hS Z.1)
    (a : chartRing B S hS Z.1 Z.2 C) (ha : a ∈ chartIdeal B S hS Z (kernelIdealSheaf B S hS j) C) :
    ringHomChartHom Z.1 Z.2 (globalFunctionsOfMap p) C r * a = 0 := by
  have h1 := map_le_ringHomIdealSheaf_obj (hX := Z.2) (φ := globalFunctionsOfMap p) I C
    (Ideal.mem_map_of_mem _ hr)
  have h2 := (congrArg (fun N ↦ _ ∈ N.obj (op C)) hI).mp
    (Stacks.Sites.smul_mem_idealSmul (kernelIdealSheaf B S hS j) ha h1)
  have h3 := (SheafOfModules.Submodule.mem_ker (𝟙 (SheafOfModules.unit _)) (op C) _).1
    ((bot_le : _ ≤ SheafOfModules.Submodule.ker (𝟙 (SheafOfModules.unit _))) (op C) h2)
  exact (mul_comm (ringHomChartHom Z.1 Z.2 (globalFunctionsOfMap p) C r) a).trans h3

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- If `𝓘 · I 𝒪_Z = 0` for the ideal `𝓘` of `j`, then a morphism that factors through multiplication
by an element of `I` kills `𝓘 F`. -/
private theorem kerIdealSmul_le_ker_globalSmul_comp (p : Z ⟶ schemeSpace U) (j : V ⟶ Z)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥)
    {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : r ∈ I)
    {F N : Space.Modules.{u, u} B S hS Z.1 Z.2} (ψ : F ⟶ N) :
    kerIdealSmul B S hS j F ≤
      SheafOfModules.Submodule.ker (Stacks.Cohomology.SiteModules.globalSmul
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Z.1 Z.2).O) (globalFunctionsOfMap p r) F ≫ ψ) := by
  refine idealPowSubmodule_le _ 1 fun C a ha m ↦ ?_
  have h := ringHomChartHom_mul_eq_zero p j I hI hr C.unop a
    ((Stacks.Sites.idealPow_one _).le C ha)
  have h1 := (smul_smul (ringHomChartHom Z.1 Z.2 (globalFunctionsOfMap p) C.unop r) a m).trans
    ((congrArg (· • m) h).trans (zero_smul _ m))
  exact (congrArg (ψ.val.app C) h1).trans (map_zero _)

/-- Let the ideal `𝓘` of `j : V ⟶ Z` satisfy `𝓘 · I 𝒪_Z = 0`, and let `g : P ⟶ F` lie in
`I Hom(P, F)`.  Then `p^*(g)` kills `𝓘 · p^*P`. -/
private theorem kerIdealSmul_le_ker_of_mem_smul (p : Z ⟶ Affine.space U) (j : V ⟶ Z)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥)
    {P F : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)} (g : P ⟶ F)
    (hg : g.hom ∈ I • (⊤ : Submodule Γ((toScheme B S hS).obj U, ⊤) (P →ₗ[_] F))) :
    kerIdealSmul B S hS j ((modulePullback B S hS p).obj ((Affine.associated U).obj P)) ≤
      SheafOfModules.Submodule.ker
        ((modulePullback B S hS p).map ((Affine.associated U).map g)) := by
  suffices h : ∀ g' : P →ₗ[Γ((toScheme B S hS).obj U, ⊤)] F, g' ∈ I • ⊤ →
      kerIdealSmul B S hS j ((modulePullback B S hS p).obj ((Affine.associated U).obj P)) ≤
        SheafOfModules.Submodule.ker
          ((modulePullback B S hS p).map ((Affine.associated U).map (ModuleCat.ofHom g'))) from
    h _ hg
  intro g' hg'
  refine Submodule.smul_induction_on hg' (fun r hr w _ ↦ ?_) fun w₁ w₂ h₁ h₂ ↦ ?_
  · exact (kerIdealSmul_le_ker_globalSmul_comp p j I hI hr _).trans
      (congrArg _ (pull_associated_map_smul p r (ModuleCat.ofHom w))).ge
  · refine le_trans (fun C m hm ↦ ?_)
      (congrArg _ (pull_associated_map_add p (ModuleCat.ofHom w₁) (ModuleCat.ofHom w₂))).ge
    exact (congrArg₂ (· + ·) (h₁ C hm) (h₂ C hm)).trans (add_zero _)

/-- Let the ideal `𝓘` of the closed immersion `j : V ⟶ Z` satisfy `𝓘 · I 𝒪_Z = 0`, and let
`c : M ⟶ F` be a morphism of modules with image in `I F`, for `M` finite.  Then `p^*(c)` factors
through the unit `p^*M ⟶ j_* j^* p^*M`. -/
theorem exists_unit_comp_eq_pull_associated_map (p : Z ⟶ Affine.space U) (j : V ⟶ Z)
    (hj : IsClosedImmersion B S hS j.hom) (I : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥)
    {M F : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)}
    [Module.Finite Γ((toScheme B S hS).obj U, ⊤) M] (c : M ⟶ F)
    (hc : LinearMap.range c.hom ≤ I • ⊤) :
    ∃ μ : (modulePushforward B S hS j).obj ((modulePullback B S hS j).obj
        ((modulePullback B S hS p).obj ((Affine.associated U).obj M))) ⟶
          (modulePullback B S hS p).obj ((Affine.associated U).obj F),
      (modulePullbackAdjunction B S hS j).unit.app _ ≫ μ =
        (modulePullback B S hS p).map ((Affine.associated U).map c) := by
  refine exists_unit_comp_eq_of_kerIdealSmul_le_ker j hj _ ?_
  obtain ⟨k, e, he⟩ := Module.Finite.exists_fin' Γ((toScheme B S hS).obj U, ⊤) M
  let P : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) :=
    ModuleCat.of _ (Fin k → Γ((toScheme B S hS).obj U, ⊤))
  let q : P ⟶ M := ModuleCat.ofHom e
  have hq : Epi q := (ModuleCat.epi_iff_surjective q).2 he
  have hr : LinearMap.range (q ≫ c).hom ≤ I • ⊤ := (LinearMap.range_comp_le_range _ _).trans hc
  have hk := kerIdealSmul_le_ker_of_mem_smul p j I hI (q ≫ c) (mem_smul_top_of_range_le hr)
  rw [Functor.map_comp, Functor.map_comp] at hk
  have := Functor.preservesEpimorphisms_of_adjunction (Affine.associatedAdjunction U)
  have := Functor.preservesEpimorphisms_of_adjunction (modulePullbackAdjunction B S hS p)
  have h2 : Epi ((modulePullback B S hS p).map ((Affine.associated U).map q)) := inferInstance
  exact kerIdealSmul_le_ker_of_epi j _ _ hk

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- Let the ideal `𝓘` of `j : V ⟶ Z` satisfy `𝓘 · I 𝒪_Z = 0`, let `J 𝒪_V = 0` and let
`A ⟶ Γ(Z, 𝒪_Z)` be injective.  Then `J I = 0`. -/
theorem mul_eq_bot_of_idealSmul_eq_bot (p : Z ⟶ Affine.space U)
    (hp : Function.Injective (globalFunctionsOfMap p)) (I J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (j : V ⟶ Z) (hJ : J ≤ RingHom.ker (globalFunctionsOfMap (j ≫ p)))
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥) :
    J * I = ⊥ := by
  have h := (baseIdealSheaf_le_kernelIdealSheaf_iff p j rfl J).2 hJ
  refine eq_bot_iff.2 (Ideal.mul_le.2 fun a ha x hx ↦ hp ?_)
  refine Eq.trans (Subtype.ext (funext fun C ↦ ?_)) (map_zero _).symm
  have h1 := ringHomChartHom_mul_eq_zero p j I hI hx C.unop _
    (h C (map_le_ringHomIdealSheaf_obj (hX := Z.2) (φ := globalFunctionsOfMap p) J C.unop
      (Ideal.mem_map_of_mem _ ha)))
  exact (congrArg (fun r ↦ ringHomChartHom Z.1 Z.2 (globalFunctionsOfMap p) C.unop r)
    (mul_comm a x)).trans ((map_mul _ _ _).trans h1)

/-- If `J I = 0` and `c : M ⟶ F` is an injective morphism of modules with image in `I F`, then `J`
annihilates `M`. -/
theorem smul_eq_zero_of_range_le {R : Type u} [CommRing R] {I J : Ideal R} (h : J * I = ⊥)
    {M F : ModuleCat.{u} R} (c : M ⟶ F) (hi : Function.Injective c)
    (hc : LinearMap.range c.hom ≤ I • ⊤) : ∀ r ∈ J, ∀ m : M, r • m = 0 := by
  refine fun r hr m ↦ hi ?_
  have h1 : r • c.hom m ∈ (J * I) • (⊤ : Submodule R F) := by
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr (hc ⟨m, rfl⟩)
  rw [h, Submodule.bot_smul, Submodule.mem_bot] at h1
  exact (c.hom.map_smul r m).trans (h1.trans (map_zero c.hom).symm)

end FourierMukai.DirectImageLocalization
