/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.FlatPullback
public import FourierMukai.DirectImageLocalization.Limits.Module
public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.BoundedInduction
public import FourierMukai.ForStacks.CategoryTheory.PullbackData.LimitTriangle

/-!
# Bounded coherent complexes over a filtered colimit of rings

Let `f : Y ⟶ Spec R` be a morphism of finite type from a Noetherian algebraic space, and `(R_j)` a
directed system of Noetherian `R`-algebras with flat transition maps and Noetherian colimit `R_∞`.
Every bounded coherent complex on `Y_∞ = Y ×_{Spec R} Spec R_∞` is the derived pullback of a bounded
coherent complex on some `Y_j = Y ×_{Spec R} Spec R_j`.

## Main results

* `FourierMukai.DirectImageLocalization.exists_iso_pull_baseChangeSystem_proj`.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

limit, derived category, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver CategoryTheory.PullbackData CategoryTheory.Pretriangulated
open scoped ZeroObject
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  {Y : AlgebraicSpaces B S hS} (f : Y ⟶ Affine.space U) {J : Type u} [Preorder J]
  (T : LimitSystem U J)

/-- A coherent module on a Noetherian algebraic space, placed in one degree, lies in
`D^b_coh(X)`. -/
private theorem dbCoh_singleFunctor_obj {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (n : ℤ) {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : coh X M) :
    DbCoh X ((DerivedCategory.singleFunctor _ n).obj M) := by
  rw [coh_eq_isCoherent] at hM
  exact (dbCoh_iff_of_isNoetherian hX _).2 ⟨DerivedCategoryB.isBounded_singleFunctor_obj n M,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_isCoherent B S hS X.1 X.2)
      n hM⟩

/-- The first object of a distinguished triangle lies in `D^b_coh(X)` if the other two do. -/
private theorem dbCoh_obj₁ {X : AlgebraicSpaces B S hS} {E Q W : D B S hS X} {i : E ⟶ Q}
    {d : Q ⟶ W} {p : W ⟶ E⟦(1 : ℤ)⟧} (h : Triangle.mk i d p ∈ distTriang (D B S hS X))
    (hQ : DbCoh X Q) (hW : DbCoh X W) : DbCoh X E :=
  have := isTriangulated_dbCoh X
  (DbCoh X).ext_of_isTriangulatedClosed₁ _ h hQ hW

/-- The objects of `D(Y_∞)` that are the pullback of an object of `D^b_coh(Y_j)` for some `j`. -/
private def descends : ObjectProperty (D B S hS (baseChangeSystem f T).limit) :=
  fun E ↦ ∃ (j : J) (C : D B S hS ((baseChangeSystem f T).stage j)), DbCoh _ C ∧
    Nonempty (E ≅ (pull ((baseChangeSystem f T).proj j)).obj C)

private instance : (descends f T).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨j, C, hC, ⟨e'⟩⟩
    exact ⟨j, C, hC, ⟨e.symm ≪≫ e'⟩⟩

private instance [Nonempty J] : (descends f T).ContainsZero where
  exists_zero := by
    let j : J := Classical.arbitrary J
    have := isTriangulated_dbCoh ((baseChangeSystem f T).stage j)
    refine ⟨0, isZero_zero _, j, 0, (DbCoh _).prop_zero, ⟨?_⟩⟩
    exact (isZero_zero _).iso ((pull _).map_isZero (isZero_zero _))

/-- A base change of the morphism of affine schemes given by a flat ring map is flat. -/
private theorem isFlatHom_of_isPullback {V V' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj V)] [IsAffine ((toScheme B S hS).obj V')] {g : V' ⟶ V}
    {X X' : AlgebraicSpaces B S hS} {g' : X' ⟶ X} {p : X ⟶ Affine.space V}
    {p' : X' ⟶ Affine.space V'} (sq : IsPullback g' p' p (representedSpaceMap B S hS g))
    (hg : (representedAffineCommRingCatHom B S hS g).hom.Flat) : IsFlatHom g' := by
  have h₀ : IsFlatHom (representedSpaceMap B S hS g) :=
    isFlat_yoneda_map B S hS g (HasRingHomProperty.iff_of_isAffine (P := @Flat) |>.2 hg)
  exact (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip h₀

/-- If the transition maps are flat, then the derived pullback along `Y_j ⟶ Y_i` preserves
`D^b_coh`. -/
private theorem dbCoh_pull_transition [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hN : ∀ j, IsNoetherianSpace ((baseChangeSystem f T).stage j)) {i j : J} (h : i ≤ j)
    {C : D B S hS ((baseChangeSystem f T).stage i)} (hC : DbCoh _ C) :
    DbCoh _ ((pull ((baseChangeSystem f T).transition h)).obj C) := by
  have hg := isFlatHom_of_isPullback (isPullback_baseChangeSystem_transition f T h) (hflat i j h)
  rw [dbCoh_iff_of_isNoetherian (hN _), DbCohC, ← coh_eq_isCoherent] at hC ⊢
  exact derivedCategoryBBounded_coh_pull_of_isFlat _ hg (hN j).2.2 hC

/-- The isomorphism between the pullback to `Y_∞` and the pullback through a later stage. -/
private noncomputable def pullProjIso {i j : J} (h : i ≤ j) :
    pull ((baseChangeSystem f T).proj i) ≅
      pull ((baseChangeSystem f T).transition h) ⋙ pull ((baseChangeSystem f T).proj j) :=
  (DerivedPullbackComposition.canonical B S hS).toPullbackData.triangle
    ((baseChangeSystem f T).proj_transition h)

variable [IsDirectedOrder J] (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
  [IsAffine ((toScheme B S hS).obj U)] [IsLocallyNoetherian ((toScheme B S hS).obj U)]
  [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
  [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
  [IsAffine ((toScheme B S hS).obj T.limit)]
  (hT : Stacks.IsStagesColimit
    (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
    (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
  (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
  (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)

include hT₀ hT hflat hY hf in
/-- If the last two objects of a distinguished triangle `E ⟶ Q ⟶ W ⟶ E⟦1⟧` descend to one stage,
then `E` descends to a stage. -/
private theorem descends_obj₁ {E : Triangle (D B S hS (baseChangeSystem f T).limit)}
    (hE : E ∈ distTriang _) {j : J} {C A : D B S hS ((baseChangeSystem f T).stage j)}
    (hC : DbCoh _ C) (hA : DbCoh _ A) (c : (pull ((baseChangeSystem f T).proj j)).obj C ≅ E.obj₂)
    (a : (pull ((baseChangeSystem f T).proj j)).obj A ≅ E.obj₃) : descends f T E.obj₁ := by
  have hcol := isColim_above_baseChangeSystem T hT₀ hT hflat hY f hf j hC hA
  obtain ⟨k, h, G, i, d, p, hG, e⟩ := hcol.exists_distTriang hE c a
  have hN (j) := isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T j) hY hf
  exact ⟨k, G, dbCoh_obj₁ hG
    (dbCoh_pull_transition f T hflat hN h hC) (dbCoh_pull_transition f T hflat hN h hA), e⟩

omit [IsDirectedOrder J] [IsAffine ((toScheme B S hS).obj T.limit)] in
include hflat hY hf in
/-- An object that descends to the stage `i` descends to every stage `j ≥ i`. -/
private theorem exists_iso_pull_of_le {i j : J} (h : i ≤ j)
    {E : D B S hS (baseChangeSystem f T).limit} {C : D B S hS ((baseChangeSystem f T).stage i)}
    (hC : DbCoh _ C) (e : E ≅ (pull ((baseChangeSystem f T).proj i)).obj C) :
    ∃ C' : D B S hS ((baseChangeSystem f T).stage j), DbCoh _ C' ∧
      Nonempty (E ≅ (pull ((baseChangeSystem f T).proj j)).obj C') :=
  ⟨_, dbCoh_pull_transition f T hflat (fun j ↦ isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T j) hY hf) h hC, ⟨e ≪≫ (pullProjIso f T h).app C⟩⟩

include hT₀ hT hflat hY hf in
/-- The objects that descend to a stage are closed under extensions: the connecting morphism of the
triangle descends to a stage by part (3), (a). -/
private theorem isTriangulatedClosed₂_descends : (descends f T).IsTriangulatedClosed₂ := by
  refine .mk' fun E hE ⟨i₁, A₁, hA₁, ⟨a₁⟩⟩ ⟨i₂, C₂, hC₂, ⟨c₂⟩⟩ ↦ ?_
  obtain ⟨j, h₁, h₂⟩ := exists_ge_ge i₁ i₂
  obtain ⟨A, hA, ⟨a⟩⟩ := exists_iso_pull_of_le f T hflat hY hf h₁ hA₁ a₁
  obtain ⟨C, hC, ⟨c⟩⟩ := exists_iso_pull_of_le f T hflat hY hf h₂ hC₂ c₂
  exact descends_obj₁ f T hT₀ hT hflat hY hf (rot_of_distTriang _ hE) hC
    (BaseChange.dbCoh_shift hA 1) c.symm
    (((pull _).commShiftIso (1 : ℤ)).app A ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso a.symm)

omit [IsAffine ((toScheme B S hS).obj U)] [IsLocallyNoetherian ((toScheme B S hS).obj U)]
  [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))] in
include hT₀ hT hflat in
/-- The projections `Y_∞ ⟶ Y_j` are flat, since `R_∞` is a filtered colimit of flat
`R_j`-algebras. -/
private theorem isFlatHom_proj (j : J) : IsFlatHom ((baseChangeSystem f T).proj j) := by
  refine isFlatHom_of_isPullback (isPullback_baseChangeSystem_proj f T j) ?_
  have := Stacks.isDirectedOrder_above j
  have : Nonempty {k // j ≤ k} := ⟨⟨j, le_rfl⟩⟩
  refine Stacks.IsStagesColimit.flat_ringHom
    (ρ := fun k : {k // j ≤ k} ↦ (representedAffineCommRingCatHom B S hS (T.transition k.2)).hom)
    (f := fun k l h ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom)
    (φ := fun k ↦ (representedAffineCommRingCatHom B S hS (T.proj k)).hom)
    (fun k l h x ↦ representedAffineCommRingCatHom_comp_apply (T.transition_comp k.2 h) x)
    (fun k x ↦ representedAffineCommRingCatHom_comp_apply (T.proj_transition k.2) x)
    (fun k x ↦ ?_)
    (fun _ _ _ h h' x ↦ representedAffineCommRingCatHom_comp_apply (T.transition_comp h h') x)
    (hT.above j) fun k ↦ hflat j k k.2
  rw [hT₀]
  exact representedAffineCommRingCatHom_id_apply _ x

include hT₀ hT hflat hY hf in
/-- A coherent module on `Y_∞`, placed in one degree, descends to a stage by part (3), (b). -/
private theorem descends_singleFunctor [Nonempty J]
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)] (n : ℤ)
    {F : Space.Modules.{u, u} B S hS (baseChangeSystem f T).limit.1 (baseChangeSystem f T).limit.2}
    (hF : coh _ F) : descends f T ((DerivedCategory.singleFunctor _ n).obj F) := by
  obtain ⟨j, G, hG, ⟨e⟩⟩ :=
    exists_iso_modulePullback_baseChangeSystem_proj T hT₀ f hT hY hf hF
  obtain ⟨e'⟩ := nonempty_singleFunctor_comp_pull_iso (isFlatHom_proj f T hT₀ hT hflat j) n
  exact ⟨j, (DerivedCategory.singleFunctor _ n).obj G,
    dbCoh_singleFunctor_obj (isNoetherianSpace_of_isPullback_of_isFiniteType
      (isPullback_baseChangeSystem_toBase f T j) hY hf) n hG,
    ⟨(DerivedCategory.singleFunctor _ n).mapIso e ≪≫ (e'.app G).symm⟩⟩

include hT₀ hT hflat hY hf in
/-- **Lemma 2.15** (`lem:limits-descent`), (c): let `f : Y ⟶ Spec R` be a morphism of
finite type from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed
system of Noetherian affine schemes `Spec R_j` over `Spec R` with flat transition maps, whose vertex
is the spectrum of the Noetherian ring `R_∞ = colim R_j`.  Every object of `D^b_coh(Y_∞)` is
isomorphic to the derived pullback of an object of `D^b_coh(Y_j)` for some `j`.

Source statement: "For every $E \in D^b_{\operatorname{coh}}(Y_\infty)$, there exist
$\mu \in \Lambda$ and $C \in D^b_{\operatorname{coh}}(Y_\mu)$ with
$E \cong \mathbf{L}p_{\mu\infty}^\ast C$." -/
@[paper Lan26m "lem:limits-descent" "(c)"]
theorem exists_iso_pull_baseChangeSystem_proj [Nonempty J]
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    {E : D B S hS (baseChangeSystem f T).limit} (hE : DbCoh _ E) :
    ∃ (j : J) (C : D B S hS ((baseChangeSystem f T).stage j)), DbCoh _ C ∧
      Nonempty (E ≅ (pull ((baseChangeSystem f T).proj j)).obj C) := by
  have := isTriangulatedClosed₂_descends f T hT₀ hT hflat hY hf
  have hN (j) := isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T j) hY hf
  have hN' : IsNoetherianSpace (baseChangeSystem f T).limit :=
    isNoetherianSpace_of_isPullback_of_isFiniteType
      (isPullback_baseChangeSystem_limitToBase f T) hY hf
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := (dbCoh_iff_of_isNoetherian hN' E).1 hE
  refine DerivedCategory.prop_of_prop_homology (descends f T) a (b + 1 - a).toNat E
    ((DerivedCategory.isGE_iff _ _).2 ha)
    ((DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hb i (by lia)) fun i ↦ ?_
  exact descends_singleFunctor f T hT₀ hT hflat hY hf i (coh_eq_isCoherent _ ▸ hcoh i)

end FourierMukai.DirectImageLocalization
