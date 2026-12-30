/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatLocalBaseChange
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Object
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
import Preliminaries.Categories.PullbackData.ColimitFactorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatPullbackEquivalence

/-!
# Factorizations on the limit of a system of affine base changes

Let `Y` be of finite type over a Noetherian affine scheme, and `Y_∞` its base change to the vertex
of a directed system of Noetherian affine schemes with flat transition morphisms.  A bounded
coherent object on `Y_∞` comes from a stage, and so do morphisms.  Hence a factorization of the
inverse image of a morphism `α` through a bounded coherent object comes from a factorization at a
stage.

## Main results

* `DCAG.DirectImageLocalization.exists_comp_eq_pull_toBase_map`: the factorization at a
stage.
* `DCAG.DirectImageLocalization.supp_subset_and_isZero_push_of_isPullback`: supports and the
  vanishing of the direct image descend along a flat local base change.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 5.2 and proof of
Lemma 5.5.

## Tags

limit, bounded coherent complex, factorization, base change
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PullbackData
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.2** (3) for a pullback square: let `R → R'` be a flat homomorphism of local rings with
`𝔪R' = 𝔪'`, `f : Y ⟶ Spec R` proper, and `Y'` the base change of `Y`, with projections `q` and `p`.
If `Lq^*C` is supported over the closed point of `Spec R'` and killed by `Rp_*`, then `C` is
supported over the closed point of `Spec R` and killed by `Rf_*`. -/
theorem supp_subset_and_isZero_push_of_isPullback {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [IsLocalRing R] [IsLocalRing R'] [Module.Flat R R']
    {T T' : BigFppfOver B S hS} {c : T' ⟶ T} {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
    {e' : (toScheme B S hS).obj T' ≅ Spec (.of R')}
    {Y Y' : AlgebraicSpaces B S hS} {q : Y' ⟶ Y} {p : Y' ⟶ yonedaSpace B S hS T'}
    {f : Y ⟶ yonedaSpace B S hS T}
    (sq : IsPullback q p f (representedSpaceMap B S hS c))
    (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    {x : Pts (yonedaSpace B S hS T)} {x' : Pts (yonedaSpace B S hS T')}
    (hx : IsClosedPt x) (hx' : IsClosedPt x') {C : D B S hS Y} (hC : Dqc Y C)
    (hs : supp _ ((pull q).obj C) ⊆ ptsMap p ⁻¹' {x'})
    (h : IsZero ((push p).obj ((pull q).obj C))) :
    supp Y C ⊆ ptsMap f ⁻¹' {x} ∧ IsZero ((push f).obj C) := by
  have hcs := isSurjective_representedSpaceMap hc hR
  have hcf := isFlatHom_representedSpaceMap hc
  have hqc := isQuasiCompact_of_isProper hf
  have hqs := isQuasiSeparated_of_isProper hf
  constructor
  · refine supp_subset_of_supp_pull_subset q ((isFlat_isStableUnderBaseChange B S hS).of_isPullback
      sq.flip hcf) (isSurjective_of_isPullback B S hS sq.flip hcs)
      (IsClosed.preimage (continuous_pointsMap B S hS f.hom) hx) hC fun y hy ↦ ?_
    have h₁ : ptsMap (representedSpaceMap B S hS c) (ptsMap p y) = ptsMap f (ptsMap q y) :=
      (congrFun (pointsMap_comp B S hS _ _ (representedSpaceMap B S hS c).hom) y).symm.trans
        ((congrArg (fun k ↦ ptsMap k y) sq.w.symm).trans
          (congrFun (pointsMap_comp B S hS _ _ f.hom) y))
    exact h₁.symm.trans ((ptsMap_representedSpaceMap_eq_iff hc hR hx hx' _).2 (hs hy))
  · have := BaseChange.flatBaseChangePulled B S hS sq hqc hqs hcf C hC
    exact isZero_of_isZero_pull_of_isFlat_of_isSurjective (representedSpaceMap B S hS c) hcf hcs _
      (qcohDerived_derivedModulePushforward_obj B S hS f hqc hqs C hC)
      (h.of_iso (asIso (DCAG.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj p)
        (smallEtaleDerivedModulePullbackCompIso B S hS p (representedSpaceMap B S hS c))
        (smallEtaleDerivedModulePullbackCompIso B S hS q f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) sq.w)) C)))

section Factor

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsLocallyNoetherian ((toScheme B S hS).obj U)] {J : Type u} [Preorder J] [IsDirectedOrder J]
  [Nonempty J] (T : LimitSystem U J) (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
  [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
  [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
  [IsAffine ((toScheme B S hS).obj T.limit)] [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
  (hT : DCAG.IsStagesColimit
    (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
    (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
  (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
  {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace Y) {f : Y ⟶ Affine.space U}
  (hf : IsFiniteType B S hS f.hom)

include hT₀ hT hflat hY hf in
/-- Let `T` be a directed system of Noetherian affine schemes over `U` with flat transition
morphisms, whose vertex is Noetherian and has the colimit of the rings as its ring, and `f : Y ⟶ U`
of finite type.  If the inverse image of `α : E ⟶ F` on the base change of `Y` to the vertex factors
through a bounded coherent object `C'`, then this factorization comes from one through a bounded
coherent object on the base change of `Y` to a stage. -/
theorem exists_comp_eq_pull_toBase_map {E F : D B S hS Y} (α : E ⟶ F)
    (hE : ∀ j, DbCoh _ ((pull ((baseChangeSystem f T).toBase j)).obj E))
    (hF : ∀ j, DbCoh _ ((pull ((baseChangeSystem f T).toBase j)).obj F))
    {C' : D B S hS (baseChangeSystem f T).limit} (hC' : DbCoh _ C')
    {γ' : (pull (baseChangeSystem f T).limitToBase).obj E ⟶ C'}
    {β' : C' ⟶ (pull (baseChangeSystem f T).limitToBase).obj F}
    (h : γ' ≫ β' = (pull (baseChangeSystem f T).limitToBase).map α) :
    ∃ (j : J) (C : D B S hS ((baseChangeSystem f T).stage j))
      (γ : (pull ((baseChangeSystem f T).toBase j)).obj E ⟶ C)
      (β : C ⟶ (pull ((baseChangeSystem f T).toBase j)).obj F),
      DbCoh _ C ∧ Nonempty ((pull ((baseChangeSystem f T).proj j)).obj C ≅ C') ∧
        γ ≫ β = (pull ((baseChangeSystem f T).toBase j)).map α := by
  obtain ⟨i, C, hC, ⟨c⟩⟩ := exists_iso_pull_baseChangeSystem_proj f T hT₀ hT hflat hY hf hC'
  have hcol {X Z} (hX) (hZ) := isColim_above_baseChangeSystem T hT₀ hT hflat hY f hf i
    (A := X) (C := Z) hX hZ
  obtain ⟨j, hij, γ, β, hγβ⟩ := LimitSystem.exists_comp_eq_map_of_isColim_above
    (P := (DerivedPullbackComposition.canonical B S hS).toPullbackData)
    (DerivedPullbackComposition.canonical B S hS).isCoherent_toPullbackData (hcol (hE i) hC)
    (hcol hC (hF i)) (hcol (hE i) (hF i)) α c h
  refine ⟨j, _, γ, β, ?_, ⟨(((DerivedPullbackComposition.canonical B S hS).toPullbackData.triangle
    ((baseChangeSystem f T).proj_transition hij)).app C).symm ≪≫ c.symm⟩, hγβ⟩
  have hN (k) := isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T k) hY hf
  have hg : IsFlatHom (representedSpaceMap B S hS (T.transition hij)) :=
    isFlat_yoneda_map B S hS _ ((HasRingHomProperty.iff_of_isAffine (P := @Flat)).2 (hflat i j hij))
  exact (dbCohSupported_le_inverseImage_pull_of_isFlatHom (hN i) (hN j)
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback
      (isPullback_baseChangeSystem_transition f T hij).flip hg) Set.univ _
      ⟨hC, Set.subset_univ _⟩).1

end Factor

end DCAG.DirectImageLocalization
