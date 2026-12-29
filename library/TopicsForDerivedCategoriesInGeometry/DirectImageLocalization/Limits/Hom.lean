/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackCompositionPullbackData
public import Preliminaries.Categories.PullbackData.FactorHom
public import Preliminaries.CommutativeAlgebra.StagesColimitAbove
public import Preliminaries.CommutativeAlgebra.StagesColimitTensor
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.HomBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.BoundedBelow
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineBoundedCoherent

/-!
# Morphisms over a filtered colimit of rings

Let `f : Y ⟶ Spec R` be a morphism of finite type from a Noetherian algebraic space, and `(R_j)` a
directed system of Noetherian `R`-algebras with flat transition maps and colimit `R_∞`.  For bounded
coherent complexes `A` and `C` on `Y_i = Y ×_{Spec R} Spec R_i`, the group of morphisms between
their pullbacks to `Y_∞` is the filtered colimit of the groups of morphisms between their pullbacks
to the `Y_j` with `j ≥ i`.

## Main results

* `DCAG.DirectImageLocalization.isColim_above_baseChangeSystem`: the filtered colimit.
* `DCAG.DirectImageLocalization.isColim_of_isPullback`: the same over a Noetherian
  algebraic space, for `A ∈ D^-_coh` and `C ∈ D_qc` bounded below.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

limit, base change, derived category, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.BaseChange
open TensorProduct CategoryTheory.PullbackData

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  {Y : AlgebraicSpaces B S hS}

/-- The map of morphism groups attached to a factorization sends `k^*x` to `k'^*x`. -/
theorem factorHom_map {Y' Y'' : AlgebraicSpaces B S hS} {t : Y'' ⟶ Y'} {k : Y' ⟶ Y} {k' : Y'' ⟶ Y}
    (h : t ≫ k = k') {A C : D B S hS Y} (x : A ⟶ C) :
    (DerivedPullbackComposition.canonical B S hS).toPullbackData.factorHom h ((pull k).map x) =
      (pull k').map x := by
  exact PullbackData.factorHom_pull_map _ h x

/-- The map of morphism groups attached to a factorization is semilinear. -/
theorem factorHom_smul {V V' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj V)]
    [IsAffine ((toScheme B S hS).obj V')] {Y' Y'' : AlgebraicSpaces B S hS} {t : Y'' ⟶ Y'}
    {k : Y' ⟶ Y} {k' : Y'' ⟶ Y} (h : t ≫ k = k') {g : V' ⟶ V} {p : Y' ⟶ Affine.space V}
    {p' : Y'' ⟶ Affine.space V'} (w : t ≫ p = p' ≫ representedSpaceMap B S hS g) {A C : D B S hS Y}
    (r : Γ((toScheme B S hS).obj V, ⊤)) (φ : (pull k).obj A ⟶ (pull k).obj C) :
    letI := linear p
    letI := linear p'
    (DerivedPullbackComposition.canonical B S hS).toPullbackData.factorHom h (r • φ) =
      (representedAffineCommRingCatHom B S hS g).hom r •
        (DerivedPullbackComposition.canonical B S hS).toPullbackData.factorHom h φ := by
  exact PullbackData.factorHom_app_comp
    (DerivedPullbackComposition.canonical B S hS).toPullbackData h
    (pull_map_mulNatTrans_app_of_comp_eq g p p' t w _ r) φ

/-- The ring homomorphism of an identity is the identity. -/
theorem representedAffineCommRingCatHom_id_apply (V : BigFppfOver B S hS)
    (x : Γ((toScheme B S hS).obj V, ⊤)) :
    (representedAffineCommRingCatHom B S hS (𝟙 V)).hom x = x := by
  have h : Scheme.Hom.appTop (𝟙 ((toScheme B S hS).obj V)) = 𝟙 _ := Scheme.Hom.id_appTop
  rw [← (toScheme B S hS).map_id V] at h
  exact congrArg (fun a ↦ a.hom x) h

/-- The ring homomorphism of a composite is the composite of the ring homomorphisms. -/
theorem representedAffineCommRingCatHom_comp_apply {V V' V'' : BigFppfOver B S hS} {g : V'' ⟶ V'}
    {g' : V' ⟶ V} {k : V'' ⟶ V} (h : g ≫ g' = k) (x : Γ((toScheme B S hS).obj V, ⊤)) :
    (representedAffineCommRingCatHom B S hS g).hom
      ((representedAffineCommRingCatHom B S hS g').hom x) =
        (representedAffineCommRingCatHom B S hS k).hom x := by
  subst h
  have h := Scheme.Hom.comp_appTop ((toScheme B S hS).map g) ((toScheme B S hS).map g')
  rw [← Functor.map_comp] at h
  exact (congrArg (fun a ↦ a.hom x) h).symm

/-- Let `T` be a directed system of affine schemes over `Spec R` with flat transition morphisms,
whose rings have the ring of its vertex as filtered colimit.  Let `Sys` be its base change to a
Noetherian algebraic space `Y` over `Spec R`.  For `A ∈ D^-_coh(Y)` and a bounded below object `C`
of `D_qc(Y)`, the morphisms between the pullbacks of `A` and `C` to the vertex of `Sys` are the
filtered colimit of the morphisms between their pullbacks to the stages. -/
theorem isColim_of_isPullback [IsAffine ((toScheme B S hS).obj U)] {J : Type*} [Preorder J]
    [IsDirectedOrder J] [Nonempty J] (T : LimitSystem U J)
    (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))] [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ j, (representedAffineCommRingCatHom B S hS (T.toBase j)).hom.Flat)
    (hY : IsNoetherianSpace Y) (f : Y ⟶ Affine.space U) (Sys : LimitSystem Y J)
    (p : ∀ j, Sys.stage j ⟶ Affine.space (T.stage j)) (p' : Sys.limit ⟶ Affine.space T.limit)
    (sq : ∀ j, IsPullback (Sys.toBase j) (p j) f (representedSpaceMap B S hS (T.toBase j)))
    (sq' : IsPullback Sys.limitToBase p' f (representedSpaceMap B S hS T.limitToBase))
    (hp : ∀ {i j} (h : i ≤ j),
      Sys.transition h ≫ p i = p j ≫ representedSpaceMap B S hS (T.transition h))
    (hp' : ∀ j, Sys.proj j ≫ p j = p' ≫ representedSpaceMap B S hS (T.proj j))
    {A C : D B S hS Y} (hA : DminusCoh Y A) (hC : Dqc Y C)
    (hC' : DerivedCategoryB.IsBoundedBelow C) :
    Sys.IsColim (DerivedPullbackComposition.canonical B S hS).toPullbackData A C := by
  have ht (j x) :
      (representedAffineCommRingCatHom B S hS (T.transition (le_refl j))).hom x = x := by
    rw [hT₀]
    exact representedAffineCommRingCatHom_id_apply _ x
  have ht' (i j k) (h : i ≤ j) (h' : j ≤ k) (x) := representedAffineCommRingCatHom_comp_apply
    (T.transition_comp h h') x
  have hρ (i j) (h : i ≤ j) (x) := representedAffineCommRingCatHom_comp_apply
    (T.transition_toBase h) x
  have hρ' (j) (x) := representedAffineCommRingCatHom_comp_apply (T.proj_toBase j) x
  let := linear f
  let := fun j ↦ linear (p j)
  let := linear p'
  exact DCAG.IsStagesColimit.of_exists_linearEquiv_tensor hρ hρ' ht ht' hT
    (fun j ↦
      exists_linearEquiv_tensor_hom_pull (T.toBase j) f (p j) _ hY (hflat j) (sq j) hA hC hC')
    (exists_linearEquiv_tensor_hom_pull T.limitToBase f p' _ hY
      (DCAG.IsStagesColimit.flat_ringHom hρ hρ' ht ht' hT hflat) sq' hA hC hC')
    (fun i j h _ _ ↦ factorHom_add _ _ _) (fun j _ _ ↦ factorHom_add _ _ _)
    (fun i j h r x ↦ (factorHom_smul (Sys.transition_toBase h) (hp h) r _).trans
      (congrArg (_ • ·) (factorHom_map _ x)))
    (fun j r x ↦ (factorHom_smul (Sys.proj_toBase j) (hp' j) r _).trans
      (congrArg (_ • ·) (factorHom_map _ x)))

/-- An algebraic space of finite type over a Noetherian affine scheme `Spec R` stays Noetherian
after base change to a Noetherian affine scheme `Spec R'`. -/
theorem isNoetherianSpace_of_isPullback_of_isFiniteType {V V' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj V)] [IsLocallyNoetherian ((toScheme B S hS).obj V)]
    [IsAffine ((toScheme B S hS).obj V')] [IsLocallyNoetherian ((toScheme B S hS).obj V')]
    {Y' : AlgebraicSpaces B S hS} {f : Y ⟶ Affine.space V} {f' : Y' ⟶ Affine.space V'} {q : Y' ⟶ Y}
    {g : Affine.space V' ⟶ Affine.space V} (sq : IsPullback q f' f g) (hY : IsNoetherianSpace Y)
    (hf : IsFiniteType B S hS f.hom) : IsNoetherianSpace Y' := by
  have hf₁ : IsFinitePresentation B S hS f.hom :=
    isFinitePresentation_of_isFiniteType B S hS Y.2 (Affine.space V).2 f.hom
      (Perfectness.Affine.isNoetherianSpace_space V).2.2 hf
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hY.2.1
        f.hom)
  have hf₂ : IsFinitePresentation B S hS f'.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hf₁
  exact isNoetherian_of_isFinitePresentation B S hS B.contains_terminal f'.hom Y'.2
    (Affine.space V').2 hf₂ (Perfectness.Affine.isNoetherianSpace_space V')

/-- **Lemma 2.15** (`lem:limits-descent`), (a): let `f : Y ⟶ Spec R` be a morphism of finite type
from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed system of
Noetherian affine schemes `Spec R_j` over `Spec R` with flat transition maps, whose vertex is the
spectrum of `R_∞ = colim R_j`.  For `A, C ∈ D^b_coh(Y_i)`, the pullbacks exhibit the morphisms
between the pullbacks of `A` and `C` to `Y_∞` as the filtered colimit, over `j ≥ i`, of the
morphisms between their pullbacks to `Y_j`.

Source statement: Suppose that $f$ is of finite type. Let $(R_\lambda)_{\lambda \in \Lambda}$ be a
system of Noetherian $R$-algebras with flat transition maps, indexed by a directed preordered set
$\Lambda$, such that $R_\infty := \operatorname{colim}_\lambda R_\lambda$ is Noetherian. [...]
For $\lambda \in \Lambda$ and $B, D \in D^b_{\operatorname{coh}}(Y_\lambda)$, the pullbacks induce a
bijection $\operatorname{colim}_{\mu \geq \lambda} \operatorname{Hom}_{D(Y_\mu)}(\mathbf{L}
p_{\lambda\mu}^\ast B, \mathbf{L}p_{\lambda\mu}^\ast D) \to \operatorname{Hom}_{D(Y_\infty)}
(\mathbf{L}p_{\lambda\infty}^\ast B, \mathbf{L}p_{\lambda\infty}^\ast D)$.

The assumption that `R_∞` is Noetherian is not needed.  The hypothesis `hT₀` says that `T` is a
functor, and `hT` that `R_∞` is the colimit of the `R_j`. -/
@[paper Lan26m "lem:limits-descent" "(a)"]
theorem isColim_above_baseChangeSystem [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)] {J : Type*} [Preorder J]
    [IsDirectedOrder J] (T : LimitSystem U J)
    (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hY : IsNoetherianSpace Y) (f : Y ⟶ Affine.space U) (hf : IsFiniteType B S hS f.hom) (i : J)
    {A C : D B S hS ((baseChangeSystem f T).stage i)} (hA : DbCoh _ A) (hC : DbCoh _ C) :
    ((baseChangeSystem f T).above i).IsColim
      (DerivedPullbackComposition.canonical B S hS).toPullbackData A C := by
  have : IsDirectedOrder {j // i ≤ j} := DCAG.isDirectedOrder_above i
  have : Nonempty {j // i ≤ j} := ⟨⟨i, le_rfl⟩⟩
  have (j : {j // i ≤ j}) : IsAffine ((toScheme B S hS).obj ((T.above i).stage j)) :=
    inferInstanceAs (IsAffine ((toScheme B S hS).obj (T.stage j)))
  have : IsAffine ((toScheme B S hS).obj (T.above i).limit) :=
    inferInstanceAs (IsAffine ((toScheme B S hS).obj T.limit))
  have hYi := isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T i) hY hf
  obtain ⟨hA', -⟩ := (Invariance.dbCoh_iff_dminusCoh_and_isGE hYi A).1 hA
  obtain ⟨-, c, hc⟩ := (Invariance.dbCoh_iff_dminusCoh_and_isGE hYi C).1 hC
  exact isColim_of_isPullback (T.above i) (fun j ↦ hT₀ j) (hT.above i) (fun j ↦ hflat i j j.2) hYi
    (baseChangeSystemSnd f T i) ((baseChangeSystem f T).above i)
    (fun j ↦ baseChangeSystemSnd f T j) (baseChangeSystemLimitSnd f T)
    (fun j ↦ isPullback_baseChangeSystem_transition f T j.2)
    (isPullback_baseChangeSystem_proj f T i)
    (fun h ↦ (isPullback_baseChangeSystem_transition f T h).w)
    (fun j ↦ (isPullback_baseChangeSystem_proj f T j).w) hA' hC.1.2
    ⟨c, fun n hn ↦ (DerivedCategory.isGE_iff C c).1 hc n hn⟩

end DCAG.DirectImageLocalization
