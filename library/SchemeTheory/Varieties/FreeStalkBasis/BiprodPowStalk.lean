/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FreeStalkBasis/BiprodPowStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic

/-!
# Stalks of a direct sum of copies of a sheaf of modules

Let `𝒢^{⊞ n}` be the direct sum of `n` copies of a sheaf of modules `𝒢` on a scheme. An additive
functor to abelian groups maps `𝒢^{⊞ n}` to the direct sum of `n` copies of its value at `𝒢`. For
stalks, it follows that a morphism `𝒢^{⊞ n} ⟶ ℳ` given by `ψ₁, …, ψₙ : 𝒢 ⟶ ℳ` is an isomorphism if
`(gⱼ) ↦ ∑ⱼ ψⱼ(gⱼ)` is bijective on stalks at every point.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.biprodPowIncl`: the `j`-th inclusion `𝒢 ⟶ 𝒢^{⊞ n}`.
* `AlgebraicGeometry.Scheme.Modules.biprodPowProj`: the `j`-th projection `𝒢^{⊞ n} ⟶ 𝒢`.
* `AlgebraicGeometry.Scheme.Modules.biprodPowDesc`: the morphism `𝒢^{⊞ n} ⟶ ℳ` given by `n`
  morphisms `𝒢 ⟶ ℳ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.biprodPowIncl_proj` and
  `AlgebraicGeometry.Scheme.Modules.biprodPow_total`: the identities of a direct sum.
* `AlgebraicGeometry.Scheme.Modules.toPresheaf_additive`: the functor from sheaves of modules to
  presheaves of abelian groups is additive.
* `AlgebraicGeometry.bijective_sum_map_biprodPowIncl`: `F(𝒢^{⊞ n})` is the direct sum of `n` copies
  of `F(𝒢)` for an additive functor `F` to abelian groups.
* `AlgebraicGeometry.isIso_biprodPowDesc_of_bijective_sum_stalkMap`: the criterion for an
  isomorphism `𝒢^{⊞ n} ⟶ ℳ`.

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

namespace Scheme.Modules

/-! ### The inclusions and projections of a power -/

/-- The `j`-th inclusion `𝒢 ⟶ 𝒢^{⊞ n}`, by recursion on `n`. -/
noncomputable def biprodPowIncl (G : X.Modules) : (n : ℕ) → (j : Fin n) → (G ⟶ G.biprodPow n)
  | 0, j => j.elim0
  | (n + 1), j => Fin.cases biprod.inl (fun i ↦ biprodPowIncl G n i ≫ biprod.inr) j

/-- The `j`-th projection `𝒢^{⊞ n} ⟶ 𝒢`, by recursion on `n`. -/
noncomputable def biprodPowProj (G : X.Modules) : (n : ℕ) → (j : Fin n) → (G.biprodPow n ⟶ G)
  | 0, j => j.elim0
  | (n + 1), j => Fin.cases biprod.fst (fun i ↦ biprod.snd ≫ biprodPowProj G n i) j

/-- The morphism `𝒢^{⊞ n} ⟶ ℳ` given by `n` morphisms `𝒢 ⟶ ℳ`, by recursion on `n`. -/
noncomputable def biprodPowDesc (G M : X.Modules) :
    (n : ℕ) → (ψ : Fin n → (G ⟶ M)) → (G.biprodPow n ⟶ M)
  | 0, _ => 0
  | (n + 1), ψ => biprod.desc (ψ 0) (biprodPowDesc G M n fun i ↦ ψ i.succ)

/-- The composite of the `j`-th inclusion with the morphism given by `ψ` is `ψ j`. -/
theorem biprodPowIncl_desc (G M : X.Modules) (n : ℕ) (ψ : Fin n → (G ⟶ M)) (j : Fin n) :
    biprodPowIncl G n j ≫ biprodPowDesc G M n ψ = ψ j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero => exact biprod.inl_desc _ _
    | succ i =>
      exact (Category.assoc _ _ _).trans ((congrArg _ (biprod.inr_desc _ _)).trans (ih _ i))

/-- The composite of the `j`-th inclusion with the `j'`-th projection is the identity if `j = j'`,
and zero otherwise. -/
theorem biprodPowIncl_proj (G : X.Modules) (n : ℕ) (j j' : Fin n) :
    biprodPowIncl G n j ≫ biprodPowProj G n j' = if j = j' then 𝟙 G else 0 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      induction j' using Fin.cases with
      | zero =>
        change (biprod.inl : G ⟶ G ⊞ G.biprodPow n) ≫ biprod.fst = _
        simp
      | succ i' =>
        change (biprod.inl : G ⟶ G ⊞ G.biprodPow n) ≫
          (biprod.snd ≫ biprodPowProj G n i') = _
        rw [← Category.assoc, biprod.inl_snd, Limits.zero_comp,
          ite_eq_right (Fin.succ_ne_zero i').symm]
    | succ i =>
      induction j' using Fin.cases with
      | zero =>
        change (biprodPowIncl G n i ≫ (biprod.inr : G.biprodPow n ⟶ G ⊞ G.biprodPow n)) ≫
          biprod.fst = _
        rw [Category.assoc, biprod.inr_fst, Limits.comp_zero,
          ite_eq_right (Fin.succ_ne_zero i)]
      | succ i' =>
        change (biprodPowIncl G n i ≫ (biprod.inr : G.biprodPow n ⟶ G ⊞ G.biprodPow n)) ≫
          (biprod.snd ≫ biprodPowProj G n i') = _
        rw [Category.assoc, ← Category.assoc (biprod.inr : G.biprodPow n ⟶ G ⊞ G.biprodPow n),
          biprod.inr_snd, Category.id_comp, ih i i']
        simp [Fin.succ_inj]

/-- If `∑ᵢ pᵢ ≫ qᵢ = 𝟙` for families `p : B ⟶ A` and `q : A ⟶ B`, then the families of `A ⊞ B`
obtained by adding the first projection and the first inclusion have the same property. -/
private theorem sum_fin_cases_fst_comp_inl (A B : X.Modules) (n : ℕ)
    (p : Fin n → (B ⟶ A)) (q : Fin n → (A ⟶ B)) (h : (∑ i, p i ≫ q i) = 𝟙 B) :
    (∑ j : Fin (n + 1),
        (Fin.cases (biprod.fst : A ⊞ B ⟶ A) (fun i ↦ biprod.snd ≫ p i) j) ≫
          (Fin.cases (biprod.inl : A ⟶ A ⊞ B) (fun i ↦ q i ≫ biprod.inr) j)) =
      𝟙 (A ⊞ B) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have e : (∑ i : Fin n, (biprod.snd ≫ p i) ≫ (q i ≫ (biprod.inr : B ⟶ A ⊞ B))) =
      (biprod.snd : A ⊞ B ⟶ B) ≫ (∑ i : Fin n, p i ≫ q i) ≫ (biprod.inr : B ⟶ A ⊞ B) := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [e, h, Category.id_comp]
  exact biprod.total

/-- The sum over `j` of the composites of the `j`-th projection with the `j`-th inclusion is the
identity. -/
theorem biprodPow_total (G : X.Modules) (n : ℕ) :
    (∑ j : Fin n, biprodPowProj G n j ≫ biprodPowIncl G n j) = 𝟙 (G.biprodPow n) := by
  induction n with
  | zero => exact (isZero_zero X.Modules).eq_of_src _ _
  | succ n ih =>
    exact sum_fin_cases_fst_comp_inl G (G.biprodPow n) n (biprodPowProj G n) (biprodPowIncl G n) ih

/-- The functor from sheaves of modules on a scheme to presheaves of abelian groups is additive. -/
theorem toPresheaf_additive (X : Scheme.{u}) : (Scheme.Modules.toPresheaf X).Additive :=
  Functor.additive_of_preserves_binary_products _

end Scheme.Modules

/-- A functor to abelian groups applied to a composite, evaluated at an element. -/
private theorem map_map_apply (F : X.Modules ⥤ AddCommGrpCat.{u}) {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (a : ToType (F.obj A)) :
    F.map g (F.map f a) = F.map (f ≫ g) a := by
  rw [F.map_comp, ConcreteCategory.comp_apply]

/-- For an additive functor `F` to abelian groups, `(cⱼ) ↦ ∑ⱼ F(inclⱼ)(cⱼ)` is a bijection from
`n`-tuples of elements of `F(𝒢)` to `F(𝒢^{⊞ n})`. -/
theorem bijective_sum_map_biprodPowIncl (F : X.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    (G : X.Modules) (n : ℕ) :
    Function.Bijective (fun c : Fin n → ToType (F.obj G) ↦
      ∑ j, F.map (Scheme.Modules.biprodPowIncl G n j) (c j)) := by
  classical
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z j ↦ F.map (Scheme.Modules.biprodPowProj G n j) z, fun c ↦ ?_, fun z ↦ ?_⟩
  · funext j
    have e (j' : Fin n) : F.map (Scheme.Modules.biprodPowProj G n j)
        (F.map (Scheme.Modules.biprodPowIncl G n j') (c j')) = if j' = j then c j' else 0 := by
      rw [map_map_apply, Scheme.Modules.biprodPowIncl_proj]
      split
      · simp
      · simp
    simp [map_sum, e]
  · have hsum : (∑ j : Fin n, F.map (Scheme.Modules.biprodPowProj G n j ≫
            Scheme.Modules.biprodPowIncl G n j)) z =
        ∑ j : Fin n, F.map (Scheme.Modules.biprodPowProj G n j ≫
            Scheme.Modules.biprodPowIncl G n j) z :=
      map_sum (AddMonoidHom.mk' (fun ψ : F.obj (G.biprodPow n) ⟶ F.obj (G.biprodPow n) ↦ ψ z)
        fun a b ↦ AddCommGrpCat.hom_add_apply a b z) _ _
    simp only [map_map_apply]
    rw [← hsum, ← F.map_sum, Scheme.Modules.biprodPow_total, F.map_id, AddCommGrpCat.id_apply]

/-- Let `ψ₁, …, ψₙ : 𝒢 ⟶ ℳ` be morphisms such that `(gⱼ) ↦ ∑ⱼ ψⱼ(gⱼ)` is a bijection from `n`-tuples
of elements of the stalk of `𝒢` to the stalk of `ℳ`, at every point. Then the morphism `𝒢^{⊞ n} ⟶ ℳ`
given by `ψ₁, …, ψₙ` is an isomorphism. -/
theorem isIso_biprodPowDesc_of_bijective_sum_stalkMap (G M : X.Modules) (n : ℕ)
    (ψ : Fin n → (G ⟶ M))
    (h : ∀ x : X, Function.Bijective
      (fun c : Fin n → ToType ((Scheme.Modules.toPresheaf X ⋙
            TopCat.Presheaf.stalkFunctor Ab.{u} x).obj G) ↦
        ∑ j, (Scheme.Modules.toPresheaf X ⋙
          TopCat.Presheaf.stalkFunctor Ab.{u} x).map (ψ j) (c j))) :
    IsIso (Scheme.Modules.biprodPowDesc G M n ψ) := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk _ fun x ↦ ?_
  have := Scheme.Modules.toPresheaf_additive X
  let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  have key : (F.map (Scheme.Modules.biprodPowDesc G M n ψ)) ∘
      (fun c : Fin n → ToType (F.obj G) ↦
        ∑ j, F.map (Scheme.Modules.biprodPowIncl G n j) (c j)) =
      fun c ↦ ∑ j, F.map (ψ j) (c j) := by
    funext c
    simp only [Function.comp_apply, map_sum, map_map_apply, Scheme.Modules.biprodPowIncl_desc]
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ((Function.Bijective.of_comp_iff _ (bijective_sum_map_biprodPowIncl F G n)).1 (key ▸ h x))

end AlgebraicGeometry

end
