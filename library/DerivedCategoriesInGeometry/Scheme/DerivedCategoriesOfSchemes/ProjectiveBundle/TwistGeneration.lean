/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveImmersionGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullPushEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperFlatSupport
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChangeIsIso
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Generation by two twists over a base

Let $q\colon Y\to X$ be a quasi-compact and quasi-separated morphism whose source embeds, locally on
$X$, in $\mathbf P^1$, and let $N$ restrict to $\mathcal O(-1)$.  An object $K$ of $D_{qc}(Y)$ with
$Rq_*K=0$ and $Rq_*(K\otimes N^\vee)=0$ is zero.

## Main results

* `DCAG.Duality.nonempty_iso_quasiCoherentDerivedPullback_obj_pushforward`: derived pushforward
  commutes with the restriction to an open subscheme of the base.
* `DCAG.Duality.isZero_of_forall_restrictedTwistFamily_hom_eq_zero`: generation by the twists on a
  locally closed subscheme of projective space.
* `DCAG.Duality.isZero_of_isZero_pushforward_of_isImmersion`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DCAG.Duality.DerivedPushforward
open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.AlgebraicGeometry.ExampleGenerator

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality

/-- Derived pullback on the derived categories with quasi-coherent cohomology. -/
local notation "Lp" => quasiCoherentDerivedPullback'
/-- Derived pushforward on the derived categories with quasi-coherent cohomology. -/
local notation "Rp" => qcqsRestrictedDerivedPushforward
/-- The adjunction between derived pullback and derived pushforward along a quasi-compact and
quasi-separated morphism, on the derived categories with quasi-coherent cohomology. -/
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- Derived pushforward commutes with the restriction to an open subscheme of the base. -/
theorem nonempty_iso_quasiCoherentDerivedPullback_obj_pushforward {U X V Y : Scheme.{u}}
    {j' : V ⟶ Y} {f' : V ⟶ U} {f : Y ⟶ X} {j : U ⟶ X} [IsOpenImmersion j]
    (sq : IsPullback j' f' f j) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f'] [CompactSpace X] [CompactSpace U]
    (K : quasiCoherentDerivedCategory Y) :
    Nonempty ((Lp j).obj ((Rp f).obj K) ≅ (Rp f').obj ((Lp j').obj K)) := by
  have := isIso_quasiCoherentDerivedBaseChange sq
    (_root_.AlgebraicGeometry.torIndependent_of_flat_right f j) K
  exact ⟨ObjectProperty.isoMk _ (asIso (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f)
    (derivedAdjunction f') (derivedPullbackCompIso f' j)
    (derivedPullbackCompIso j' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) sq.w)) K.obj))⟩

/-- An object of $D_{qc}(Y)$ vanishes as soon as its restrictions to the members of an open cover
do. -/
private theorem isZero_of_forall_isZero_quasiCoherentDerivedPullback {Y : Scheme.{u}}
    (K : quasiCoherentDerivedCategory Y)
    (h : ∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ IsZero ((Lp V.ι).obj K)) : IsZero K := by
  refine IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) K ?_
  refine DCAG.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj K.obj fun n ↦ ?_
  refine (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj _ _).2
    fun y ↦ (AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff _ y _).2 ?_
  obtain ⟨V, hy, hV⟩ := h y
  refine (isZero_derivedRestrict_iff_forall_isZero_stalk V K.obj).1 ?_ n y hy
  let e := (OpenImmersion.derivedRestrictPushforwardAdjunction V.ι).leftAdjointUniq
    (derivedAdjunction V.ι)
  exact ((ObjectProperty.ι _).map_isZero hV).of_iso (e.app K.obj)

section Pushforward

variable {X Y : Scheme.{u}} (q : Y ⟶ X) [QuasiCompact q] [QuasiSeparated q] [CompactSpace X]
  {N N' : quasiCoherentDerivedCategory Y} [ExactPairing N N']

/-- If $Rq_*K=0$, then $K$ receives only zero from the shifts of $\mathcal O_Y$. -/
private theorem hom_eq_zero_of_isZero_pushforward {K : quasiCoherentDerivedCategory Y}
    (h : IsZero ((Rp q).obj K)) (a : ℤ) (f : (𝟙_ (quasiCoherentDerivedCategory Y))⟦a⟧ ⟶ K) :
    f = 0 := by
  let := commShift_quasiCoherentDerivedPullback q (isQuasicoherent_homology_derivedPullback' q)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  let e := (shiftFunctor _ a).mapIso (Functor.Monoidal.εIso (Lp q)) ≪≫
    (((Lp q).commShiftIso a).app (𝟙_ _)).symm
  rw [← cancel_epi e.inv, comp_zero]
  exact ((adjQ q).homEquiv _ _).injective (h.eq_of_tgt _ _)

/-- If $Rq_*(K\otimes N^\vee)=0$, then $K$ receives only zero from the shifts of $N$. -/
private theorem hom_dual_eq_zero_of_isZero_pushforward {K : quasiCoherentDerivedCategory Y}
    (h : IsZero ((Rp q).obj (K ⊗ N'))) (a : ℤ) (f : N⟦a⟧ ⟶ K) : f = 0 := by
  let e := (shiftFunctor _ a).mapIso (λ_ N).symm ≪≫
    (((MonoidalCategory.tensorRight N).commShiftIso a).app (𝟙_ _)).symm
  rw [← cancel_epi e.inv, comp_zero]
  exact ((tensorRightAdjunction N N').homEquiv _ _).injective
    ((hom_eq_zero_of_isZero_pushforward q h a _).trans
      (hom_eq_zero_of_isZero_pushforward q h a _).symm)

attribute [local instance] ExactPairing.map in
/-- Suppose that the restrictions of $\mathcal O_Y$ and $N$ generate $D_{qc}(q^{-1}(U))$ for the
members $U$ of an affine open cover of $X$.  If $Rq_*K=0$ and $Rq_*(K\otimes N^\vee)=0$, then
$K=0$. -/
private theorem isZero_of_isZero_pushforward_of_isZero_pushforward_tensor [QuasiSeparatedSpace X]
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∀ L : quasiCoherentDerivedCategory (q ⁻¹ᵁ U).toScheme,
        (∀ (a : ℤ) (f : (𝟙_ (quasiCoherentDerivedCategory _))⟦a⟧ ⟶ L), f = 0) →
        (∀ (a : ℤ) (f : ((Lp (q ⁻¹ᵁ U).ι).obj N)⟦a⟧ ⟶ L), f = 0) → IsZero L)
    (K : quasiCoherentDerivedCategory Y) (h : IsZero ((Rp q).obj K))
    (h' : IsZero ((Rp q).obj (K ⊗ N'))) : IsZero K := by
  refine isZero_of_forall_isZero_quasiCoherentDerivedPullback K fun y ↦ ?_
  obtain ⟨U, hx, hU, hg⟩ := hN (q y)
  have : IsAffine U := hU
  have := (adjQ U.ι).left_adjoint_additive
  refine ⟨q ⁻¹ᵁ U, hx, hg _ ?_ ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_quasiCoherentDerivedPullback_obj_pushforward
      (isPullback_morphismRestrict q U).flip K
    exact hom_eq_zero_of_isZero_pushforward (q ∣_ U) (((Lp U.ι).map_isZero h).of_iso e.symm)
  · obtain ⟨e⟩ := nonempty_iso_quasiCoherentDerivedPullback_obj_pushforward
      (isPullback_morphismRestrict q U).flip (K ⊗ N')
    exact hom_dual_eq_zero_of_isZero_pushforward (q ∣_ U) (N' := (Lp (q ⁻¹ᵁ U).ι).obj N')
      ((((Lp U.ι).map_isZero h').of_iso e.symm).of_iso
        ((Rp (q ∣_ U)).mapIso (Functor.Monoidal.μIso (Lp (q ⁻¹ᵁ U).ι) K N')))

end Pushforward

section Twists

variable {A : Type u} [CommRing A] {n : ℕ} {W : Scheme.{u}}
  (i : W ⟶ AlgebraicGeometry.Proj (polyGrading A n))

/-- If `W` is a quasi-compact locally closed subscheme of $\mathbf P^n_A$, then an object of
$D_{qc}(W)$ without morphisms from the shifts of $\mathcal O(-j)|_W$, $0\le j\le n$, is zero. -/
theorem isZero_of_forall_restrictedTwistFamily_hom_eq_zero [IsImmersion i] [CompactSpace W]
    (L : quasiCoherentDerivedCategory W)
    (h : ∀ (j : Fin (n + 1)) (a : ℤ)
      (f : (singleQuasiCoherentDegreeZero (restrictedTwistFamily i j))⟦a⟧ ⟶ L), f = 0) :
    IsZero L := by
  refine isWeakTriangulatedGenerator_restrictedTwistSum i L ?_
  rintro Z f ⟨T, a, e, hT⟩
  obtain ⟨⟩ := hT
  rw [← cancel_epi e.inv, comp_zero]
  generalize e.inv ≫ f = g
  let F := restrictedTwistFamily i
  have hs : 𝟙 (restrictedTwistSum i) = ∑ j, (quasiCoherentSingleMap (biproduct.π F j) ≫
      quasiCoherentSingleMap (biproduct.ι F j) : restrictedTwistSum i ⟶ restrictedTwistSum i) := by
    refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_sum]
    exact ((DerivedCategory.singleFunctor W.Modules 0).map_id _).symm.trans
      ((congrArg _ (biproduct.total (f := F)).symm).trans
        ((Functor.map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ Functor.map_comp _ _ _)))
  have hg : g = (shiftFunctor _ a).map (𝟙 (restrictedTwistSum i)) ≫ g := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hg, hs, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact (congrArg (· ≫ g) ((shiftFunctor _ a).map_comp _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg _ (h j a _)).trans comp_zero))

end Twists

/-- The unit of $D_{qc}(W)$ is the restriction of the twist $\mathcal O(0)$. -/
private theorem nonempty_iso_restrictedTwistFamily_zero {A : Type u} [CommRing A] {n : ℕ}
    {W : Scheme.{u}} (i : W ⟶ AlgebraicGeometry.Proj (polyGrading A n)) :
    Nonempty (singleQuasiCoherentDegreeZero (restrictedTwistFamily i 0) ≅
      𝟙_ (quasiCoherentDerivedCategory W)) := by
  have e : restrictedTwistFamily i 0 ≅ (SheafOfModules.unit W.ringCatSheaf : W.Modules) :=
    (Scheme.Modules.pullback i).mapIso
      (DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading A n)) ≪≫
      Scheme.Modules.pullbackUnitIso i
  have : (SheafOfModules.unit W.ringCatSheaf : W.Modules).IsQuasicoherent := inferInstance
  exact ⟨quasiCoherentSingleIso e ≪≫ eqToIso (tensorUnit_quasiCoherentDerivedCategory W).symm⟩

/-- Suppose that for the members $U$ of an affine open cover of $X$ there are an immersion
$q^{-1}(U)\to\mathbf P^1_A$ and an isomorphism of $N|_{q^{-1}(U)}$ with the restriction of
$\mathcal O(-1)$.  If $Rq_*K=0$ and $Rq_*(K\otimes N^\vee)=0$, then $K=0$. -/
theorem isZero_of_isZero_pushforward_of_isImmersion {X Y : Scheme.{u}} (q : Y ⟶ X)
    [QuasiCompact q] [QuasiSeparated q] [CompactSpace X] [QuasiSeparatedSpace X]
    {N N' : quasiCoherentDerivedCategory Y} [ExactPairing N N']
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ ∃ (A : Type u) (_ : CommRing A)
      (i : (q ⁻¹ᵁ U).toScheme ⟶ AlgebraicGeometry.Proj (polyGrading A 1)), IsImmersion i ∧
        Nonempty (singleQuasiCoherentDegreeZero (restrictedTwistFamily i 1) ≅
          (Lp (q ⁻¹ᵁ U).ι).obj N))
    (K : quasiCoherentDerivedCategory Y) (h : IsZero ((Rp q).obj K))
    (h' : IsZero ((Rp q).obj (K ⊗ N'))) : IsZero K := by
  refine isZero_of_isZero_pushforward_of_isZero_pushforward_tensor q (N := N) (fun x ↦ ?_) K h h'
  obtain ⟨U, hx, hU, A, _, i, hi, ⟨e₁⟩⟩ := hN x
  refine ⟨U, hx, hU, fun L h₀ h₁ ↦ ?_⟩
  have : IsAffine U := hU
  have : CompactSpace (q ⁻¹ᵁ U).toScheme := QuasiCompact.compactSpace_of_compactSpace (q ∣_ U)
  obtain ⟨e₀⟩ := nonempty_iso_restrictedTwistFamily_zero i
  have key {S T : quasiCoherentDerivedCategory (q ⁻¹ᵁ U).toScheme} (e : S ≅ T)
      (hT : ∀ (a : ℤ) (f : T⟦a⟧ ⟶ L), f = 0) (a : ℤ) (f : S⟦a⟧ ⟶ L) : f = 0 := by
    rw [← cancel_epi ((shiftFunctor _ a).mapIso e).inv, comp_zero]
    exact hT a _
  refine isZero_of_forall_restrictedTwistFamily_hom_eq_zero i L fun j ↦ ?_
  fin_cases j
  · exact key e₀ h₀
  · exact key e₁ h₁

end DCAG.Duality
