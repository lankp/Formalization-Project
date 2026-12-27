/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.BaseIdeal.Defs
public import FourierMukai.DirectImageLocalization.Koszul.Defs
public import FourierMukai.DirectImageLocalization.StructureUnit
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionIdealQuotient
import FourierMukai.AlgebraicSpace.PushforwardShift
import FourierMukai.BaseChange.BoundedCoherent.SingleModule
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.DirectImageLocalization.AffineBase
import FourierMukai.DirectImageLocalization.AscentCriterion
import FourierMukai.DirectImageLocalization.BaseIdeal.AnnihilatedModule
import FourierMukai.DirectImageLocalization.ClosedImmersionSquare
import FourierMukai.DirectImageLocalization.Lift
import FourierMukai.ForMathlib.Algebra.Category.FGModuleCat.SerreClass
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.MapSingle
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.SingleFactorization
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Square
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.ShiftFactorization
import FourierMukai.ForStacks.Homology.Perfect.MinimalCover
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage

/-!
# Ascent of localization along a closed immersion

Let `(S, 𝔫)` be a Noetherian local ring and let `p : Z ⟶ Spec S` be a proper morphism of algebraic
spaces with `𝒪_{Spec S} ≅ Rp_* 𝒪_Z`.  Let `j : V ⟶ Z` be a closed immersion with ideal `𝓘` and let
`J` be an ideal of `S` with `𝓘 · 𝔫 𝒪_Z = 0` and `J 𝒪_V = 0`.  If the functor `Φ_{p'}` of the induced
morphism `p' : V ⟶ Spec (S / J)` is an equivalence, then so is `Φ_p`.

An object `N` of `D^b_coh(S)` is the cone of `M[n] ⟶ A` with `A` a bounded complex of finite free
modules and `M` a submodule of `𝔫 A^{-n}`.  As `J 𝔫 = 0`, the module `M` comes from `S / J`, where
`Φ_{p'}` lifts it to `V`.

The affine scheme `Spec S` is an affine object `U` of the big fppf site with `S = Γ(U, 𝒪_U)`.

## Main results

* `FourierMukai.DirectImageLocalization.isEquivalence_quotientPushTop_of_isClosedImmersion`: the
  theorem.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 6.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04CJ, 04XY, 04XZ, 064Q, 066E and 06XS.

## Tags

derived direct image, Verdier quotient, localization, closed immersion, local ring
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- Let `N` be a bounded complex with finite cohomology over a Noetherian ring.  Then there is an
arbitrarily large `n` with `N ∈ D^{≥ -n}`, and the shift `N[-n]` is of the same kind. -/
private theorem exists_isGE_and_boundedFinite_shift {R : Type u} [CommRing R] [IsNoetherianRing R]
    {N : DerivedCategory (ModuleCat.{u} R)}
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun M : ModuleCat.{u} R ↦ Module.Finite R M) N) (m : ℤ) :
    ∃ n : ℤ, m ≤ n ∧ N.IsGE (-n) ∧
      DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} R ↦ Module.Finite R M) (N⟦-n⟧) := by
  obtain ⟨⟨⟨a₀, h₀⟩, -⟩, -⟩ := id hN
  have := DerivedCategoryB.derivedCategoryBBounded_isStableUnderShift _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass (ModuleCat.isFG.{u} R))
  refine ⟨max m (-a₀), le_max_left _ _, (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ h₀ i ?_,
    (DerivedCategoryB.derivedCategoryBBounded (ModuleCat.isFG.{u} R)).le_shift _ _ hN⟩
  have := le_max_right m (-a₀)
  lia

/-- The shift of a bounded complex of finite free modules is one. -/
private theorem finite_free_shift {R : Type u} [CommRing R]
    {A : CochainComplex (ModuleCat.{u} R) ℤ}
    (hb : ∃ a b : ℤ, A.IsStrictlyGE a ∧ A.IsStrictlyLE b)
    (hA : ∀ i, Module.Finite R (A.X i) ∧ Module.Free R (A.X i)) (n : ℤ) :
    (∃ a b : ℤ, (A⟦n⟧).IsStrictlyGE a ∧ (A⟦n⟧).IsStrictlyLE b) ∧
      ∀ i, Module.Finite R ((A⟦n⟧).X i) ∧ Module.Free R ((A⟦n⟧).X i) := by
  obtain ⟨a₀, b₀, _, _⟩ := hb
  exact ⟨⟨a₀ - n, b₀ - n, A.isStrictlyGE_shift a₀ n _ (by lia),
    A.isStrictlyLE_shift b₀ n _ (by lia)⟩, fun i ↦ hA (i + n)⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Z V : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- **Theorem 6.6** (`thm:ascent`), Equation (`eq:ascent-mu`): let `A` be a bounded above complex of
free modules, let `c : M ⟶ A⁰` be a morphism with `c ≫ d = 0` and let `p^*(c)` factor as an
epimorphism `π : p^*M ⟶ W` followed by `μ`.  Then `Lp^*(c)` is `Lp^*M ⟶ p^*M ⟶ W` followed by a
morphism `W ⟶ Lp^*A`. -/
private theorem exists_pullAffine_map_mkHomFromSingle (p : Z ⟶ Affine.space U)
    {M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)}
    (A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ) (b : ℤ)
    (hb : A.IsStrictlyLE b) (hA : ∀ i, Module.Free Γ((toScheme B S hS).obj U, ⊤) (A.X i))
    (c : M ⟶ A.X 0) (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ A.d 0 j = 0)
    {W : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)}
    (π : (modulePullback B S hS p).obj ((Affine.associated U).obj M) ⟶ W) (hπ : Epi π)
    (μ : W ⟶ (modulePullback B S hS p).obj ((Affine.associated U).obj (A.X 0)))
    (h : π ≫ μ = (modulePullback B S hS p).map ((Affine.associated U).map c)) :
    ∃ k : (DerivedCategory.singleFunctor _ 0).obj W ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A),
      (pull p).map ((Affine.singleFunctorDerivedAssociatedIso U 0).hom.app M) ≫
          smallEtaleDerivedToOrdinaryPullbackSingle p _ 0 ≫
            (DerivedCategory.singleFunctor _ 0).map π ≫ k =
        (pullAffine p).map (DerivedCategory.Q.map (HomologicalComplex.mkHomFromSingle c hc)) := by
  let K : CochainComplex (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (Affine.space U))) ℤ :=
    ((Affine.associated U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A
  have hK : CochainComplex.IsStrictlyLE K b := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    (Affine.associated U).map_isZero (A.isZero_of_isStrictlyLE b i hi)
  obtain ⟨hc', h₁⟩ := (Affine.associated U).mapDerivedCategory_map_mkHomFromSingle c hc
  obtain ⟨k, hk⟩ := exists_toOrdinaryPullbackSingle_comp_eq p K b
    (fun n ↦ have := hA n; isFlat_representedAffineAssociated_obj B S hS U (A.X n))
    ((Affine.associated U).map c) hc' π hπ μ h
  refine ⟨k ≫ (pull p).map ((Affine.associated U).mapDerivedCategoryFactors.inv.app A), ?_⟩
  exact Functor.comp_eq_map_of_eq (pull p) h₁ hk

/-- **Theorem 6.6** (`thm:ascent`), the morphisms `t`, `π` and `μ`: in the situation of the theorem,
let `c : M ⟶ F` be an injective morphism of modules with image in `I F`, for `M` finite and `I` with
`𝓘 · I 𝒪_Z = 0`.  Then there are `G ∈ D^b_coh(Z)` and `t : Lp^*M ⟶ G` with `Rp_*(t)` an isomorphism,
such that `Lp^*M ⟶ p^*M` followed by an epimorphism `π : p^*M ⟶ W` factors through `t`, and `p^*(c)`
factors through `π`. -/
private theorem exists_hom_push_and_epi (hU : IsNoetherianSpace (Affine.space U))
    (p : Z ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (I J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (j : V ⟶ Z) (hj : IsClosedImmersion B S hS j.hom)
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j) (baseIdealSheaf p I) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J)) (hp' : p' ≫ specQuotientHom J = j ≫ p)
    (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
    (hp'' : IsProperHom p') (hE : (quotientPushTop p' hU' hp'').IsEquivalence)
    {M F : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)}
    [Module.Finite Γ((toScheme B S hS).obj U, ⊤) M] (c : M ⟶ F) (hi : Function.Injective c)
    (hc : LinearMap.range c.hom ≤ I • ⊤) :
    ∃ (G : D B S hS Z) (_ : DbCoh Z G)
      (t : (pull p).obj ((DerivedCategory.singleFunctor _ 0).obj ((Affine.associated U).obj M)) ⟶ G)
      (W : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (π : (modulePullback B S hS p).obj ((Affine.associated U).obj M) ⟶ W)
      (g : G ⟶ (DerivedCategory.singleFunctor _ 0).obj W)
      (μ : W ⟶ (modulePullback B S hS p).obj ((Affine.associated U).obj F)),
      IsIso ((push p).map t) ∧ Epi π ∧
      t ≫ g = smallEtaleDerivedToOrdinaryPullbackSingle p _ 0 ≫
          (DerivedCategory.singleFunctor _ 0).map π ∧
      π ≫ μ = (modulePullback B S hS p).map ((Affine.associated U).map c) := by
  have hR : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom p hU hp
  have hinj := ((isStructureUnitIso_iff_bijective_globalFunctionsOfMap p hp).1 h).1.1
  have hJ := (exists_comp_specQuotientHom_iff (j ≫ p) J).1 ⟨p', hp'⟩
  have hM := smul_eq_zero_of_range_le (mul_eq_bot_of_idealSmul_eq_bot p hinj I J j hJ hI) c hi hc
  have hF := (coh_eq_isCoherent _).le _ ((Affine.coh_associated_iff U M).2 inferInstance)
  have := hE.full
  have := hE.essSurj
  obtain ⟨G, hG, t, K, π, g, ht, hg, hπ⟩ := exists_hom_push_of_closedImmersion hp'.symm hj
    (isClosedImmersion_specQuotientHom J) hU' hp'' _ hF (isIso_unit_associated J M hM)
    (h.isIso_unit_app hp (BaseChange.dbCoh_le_dqc _
      ((BaseChange.dbCoh_iff_of_isNoetherian hU _).2 (BaseChange.dbCohC_singleFunctor_obj hF))))
  obtain ⟨μ, hμ⟩ := exists_unit_comp_eq_pull_associated_map p j hj I hI c hc
  obtain ⟨he, μ', hμ'⟩ :=
    (modulePullbackAdjunction B S hS j).epi_and_exists_comp_eq_of_isIso_homEquiv_symm π hπ
      (epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated B S hS j hj
      (essImage_modulePushforward_of_annihilatedByKerIdeal B S hS j hj) _) μ
  exact ⟨(push j).obj G, BaseChange.dbCoh_push_of_isProper j hZ
    (isProper_of_isClosedImmersion B S hS V.2 Z.2 j.hom hj) hG, t, _, π, g, μ', ht, he, hg,
    hμ'.trans hμ⟩

/-- The derived pullback `D(S) ⥤ D(Z)` is an exact functor. -/
theorem exists_commShift_isTriangulated_pullAffine (p : Z ⟶ Affine.space U) :
    ∃ _ : (pullAffine p).CommShift ℤ, (pullAffine p).IsTriangulated := by
  let _ : (pull p).CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS p
  have : (pull p).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS p
  exact ⟨(inferInstance : (Affine.derivedAssociated U ⋙ pull p).CommShift ℤ),
    inferInstanceAs ((Affine.derivedAssociated U ⋙ pull p).IsTriangulated)⟩

/-- **Theorem 6.6** (`thm:ascent`), the data of Lemma 6.5 for `n = 0`: in the situation of the
theorem, let `N ∈ D^b_coh(S)` lie in `D^{≥ 0}`.  Then there are a distinguished triangle
`M ⟶ A ⟶ N ⟶ M[1]` with `A` a bounded complex of finite free modules, and a factorization of
`Lp^*M ⟶ Lp^*A` through `t : Lp^*M ⟶ G` as in Lemma 6.5. -/
private theorem exists_triangle_of_isGE_zero (hU : IsNoetherianSpace (Affine.space U))
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (p : Z ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (j : V ⟶ Z) (hj : IsClosedImmersion B S hS j.hom)
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J)) (hp' : p' ≫ specQuotientHom J = j ≫ p)
    (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
    (hp'' : IsProperHom p') (hE : (quotientPushTop p' hU' hp'').IsEquivalence)
    (N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)))
    (hN : DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} _ ↦ Module.Finite Γ((toScheme B S hS).obj U, ⊤) M) N)
    (hN₀ : N.IsGE 0) :
    ∃ (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
      (A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ),
      (∃ a b : ℤ, A.IsStrictlyGE a ∧ A.IsStrictlyLE b) ∧
      (∀ i, Module.Finite Γ((toScheme B S hS).obj U, ⊤) (A.X i) ∧
        Module.Free Γ((toScheme B S hS).obj U, ⊤) (A.X i)) ∧
      ∃ (c : (DerivedCategory.singleFunctor _ 0).obj M ⟶ DerivedCategory.Q.obj A)
        (a : DerivedCategory.Q.obj A ⟶ N)
        (b : N ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧),
        Triangle.mk c a b ∈ distTriang _ ∧
        ∃ (G : D B S hS Z) (_ : DbCoh Z G)
          (t : (pullAffine p).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶ G)
          (cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A)),
          t ≫ cZ = (pullAffine p).map c ∧ IsIso ((push p).map t) ∧
          ∀ E : D B S hS Z, E.IsGE 0 → ∀ f : (pullAffine p).obj N ⟶ E,
            (cZ ≫ (pullAffine p).map a) ≫ f = 0 := by
  have hR : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨_, _⟩ := exists_commShift_isTriangulated_pullAffine p
  obtain ⟨M, A, c, hc, a, b, hA₀, ⟨b₀, hb₀⟩, hA, hci, hcr, hT⟩ :=
    StacksDraft.Perfect.exists_triangle_range_le_maximalIdeal_smul hN 0 hN₀
  have := (hA 0).1
  have hM : Module.Finite Γ((toScheme B S hS).obj U, ⊤) M := Module.Finite.of_injective c.hom hci
  obtain ⟨G, hG, t, W, π, g, μ, ht, hπ, hg, hμ⟩ :=
    exists_hom_push_and_epi hU p hp h _ J j hj hI p' hp' hU' hp'' hE c hci hcr
  obtain ⟨k, hk⟩ :=
    exists_pullAffine_map_mkHomFromSingle p A b₀ hb₀ (fun i ↦ (hA i).2) c hc π hπ μ hμ
  let σ := (pull p).mapIso ((Affine.singleFunctorDerivedAssociatedIso U 0).app M)
  have hL := isLE_pull p (m := 0) (isLE_singleFunctor_zero (X := Affine.space U)
    ((Affine.associated U).obj M))
  have key := DerivedCategory.comp_eq_and_comp_eq_zero_of_epi _
    (isIso_homologyMap_toOrdinaryPullbackSingle p _ 0) π hπ hg σ hk
  refine ⟨M, A, ⟨0, b₀, hA₀, hb₀⟩, hA, _, a, b, hT, G, hG, σ.hom ≫ t, g ≫ k, key.1,
    isIso_map_comp (push p) σ.hom t inferInstance ht, fun E hE f ↦ ?_⟩
  exact (Category.assoc _ _ _).trans (key.2 E hE _
    ((((pullAffine p).map_comp_assoc _ _ _).symm.trans
      (congrArg (fun x ↦ (pullAffine p).map x ≫ f) (comp_distTriang_mor_zero₁₂ _ hT))).trans
      ((congrArg (· ≫ f) ((pullAffine p).map_zero _ _)).trans zero_comp)))

/-- The data of Lemma 6.5 for `N[-n]` in degree `0` give, after a shift by `n`, the data for `N` in
degree `-n`. -/
private theorem exists_shift_data (p : Z ⟶ Affine.space U) (n : ℤ)
    {N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))}
    {M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)}
    {A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ}
    {c : (DerivedCategory.singleFunctor _ 0).obj M ⟶ DerivedCategory.Q.obj A}
    {a : DerivedCategory.Q.obj A ⟶ N⟦-n⟧}
    {b : N⟦-n⟧ ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk c a b ∈ distTriang _) {G : D B S hS Z} (hG : DbCoh Z G)
    {t : (pullAffine p).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶ G}
    {cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A)}
    (hc : t ≫ cZ = (pullAffine p).map c) (ht : IsIso ((push p).map t))
    (hz : ∀ E : D B S hS Z, E.IsGE 0 → ∀ f : (pullAffine p).obj (N⟦-n⟧) ⟶ E,
      (cZ ≫ (pullAffine p).map a) ≫ f = 0) :
    ∃ (c : ((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧ ⟶ DerivedCategory.Q.obj (A⟦n⟧))
      (a : DerivedCategory.Q.obj (A⟦n⟧) ⟶ N)
      (b : N ⟶ (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧)⟦(1 : ℤ)⟧),
      Triangle.mk c a b ∈ distTriang _ ∧
      ∃ (G : D B S hS Z) (_ : DbCoh Z G)
        (t : (pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧) ⟶ G)
        (cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj (A⟦n⟧))),
        t ≫ cZ = (pullAffine p).map c ∧ IsIso ((push p).map t) ∧
        cZ ≫ (pullAffine p).map a ≫
          (DerivedCategory.TStructure.t.truncGEπ (-n)).app ((pullAffine p).obj N) = 0 := by
  obtain ⟨_, _⟩ := exists_commShift_isTriangulated_pullAffine p
  obtain ⟨c₁, a₁, b₁, cZ₁, hT₁, hc₁, hz₁⟩ :=
    exists_shift_triangle_and_factorization (pullAffine p) hT hc n
      ((DerivedCategory.Q.commShiftIso n).symm.app A) (shiftNegShift N n)
  refine ⟨c₁, a₁, b₁, hT₁, G⟦n⟧, BaseChange.dbCoh_shift hG n, _, cZ₁, hc₁, ?_, ?_⟩
  · exact isIso_map_comp (push p) _ _ inferInstance ((NatIso.isIso_map_iff
      ((push p).commShiftIso n) t).2 ((shiftFunctor _ n).map_isIso _))
  · have h₁ := DerivedCategory.TStructure.t.shift_map_comp_eq_zero hz n
      (E := (DerivedCategory.TStructure.t.truncGE (-n)).obj ((pullAffine p).obj N)) inferInstance
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₁).trans ?_)
    exact (Category.assoc _ _ _).trans (h₁ _)

/-- **Theorem 6.6** (`thm:ascent`).

Source statement: "Let $(S,\mathfrak{n})$ be a Noetherian local ring and
$p\colon Z \to \operatorname{Spec}(S)$ be a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}p_\ast\mathcal{O}_Z$.  Consider an ideal
$J \subseteq S$ and a closed immersion $j\colon V \to Z$ of algebraic spaces with ideal
$\mathcal{I} \subseteq \mathcal{O}_Z$.  Suppose that
$\mathcal{I} \cdot \mathfrak{n}\mathcal{O}_Z = 0$ and $J\mathcal{O}_V = 0$.  Denote by
$p^\prime\colon V \to \operatorname{Spec}(S/J)$ the morphism induced by $p \circ j$.  Then
$p^\prime$ is proper.  Moreover, if $\Phi_{p^\prime}$ is an equivalence, then so is $\Phi_p$."

The hypothesis $J\mathcal{O}_V = 0$ is the existence of `p'`, by Lemma 6.4 (1)
(`exists_comp_specQuotientHom_iff`).  That `Spec (S / J)` is Noetherian is an argument of the
functor `Φ_{p'}`. -/
@[paper Lan26m "thm:ascent"]
theorem isEquivalence_quotientPushTop_of_isClosedImmersion
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U))
    (p : Z ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (j : V ⟶ Z) (hj : IsClosedImmersion B S hS j.hom)
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J))
    (hp' : p' ≫ specQuotientHom J = j ≫ p) :
    IsProperHom p' ∧ ∀ (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp'' : IsProperHom p'),
      (quotientPushTop p' hU' hp'').IsEquivalence → (quotientPushTop p hU hp).IsEquivalence := by
  refine ⟨isProperHom_of_comp_specQuotientHom hp' (isProper_comp B S hS V.2 Z.2 (Affine.space U).2
    j.hom p.hom (isProper_of_isClosedImmersion B S hS V.2 Z.2 j.hom hj) hp), fun hU' hp'' hE ↦ ?_⟩
  refine isEquivalence_quotientPushTop_of_exists_triangle hU p hp h fun N hN m ↦ ?_
  have hR : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨n, hn, hNn, hN'⟩ := exists_isGE_and_boundedFinite_shift hN m
  obtain ⟨M, A, hb, hA, c, a, b, hT, G, hG, t, cZ, hc, ht, hz⟩ :=
    exists_triangle_of_isGE_zero hU p hp h J j hj hI p' hp' hU' hp'' hE (N⟦-n⟧) hN'
      (DerivedCategory.TStructure.t.isGE_shift N (-n) (-n) 0 (by lia))
  obtain ⟨hb', hA'⟩ := finite_free_shift hb hA n
  exact ⟨n, hn, M, A⟦n⟧, hb', hA', exists_shift_data p n hT hG hc ht hz⟩

end FourierMukai.DirectImageLocalization
