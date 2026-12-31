/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/CartesianSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.Category.Ring.PushoutTensorComparison
public import Preliminaries.CommutativeAlgebra.Descent.FiniteTensorDescent
public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction

/-!
# The sheaf axiom for cartesian presheaves of modules

Let `R` be a presheaf of commutative rings on a category and `M` a cartesian presheaf of
`R`-modules. Then `M` satisfies the sheaf axiom for a finite family `V i ⟶ U` with `R(U) ⟶ ∏ R(V i)`
faithfully flat and pushouts of rings over the double overlaps.

## Main results

* `DCAG.Sites.isSheafFor_of_finite_tensor_descent`: the sheaf axiom for a presheaf of sets whose
  sections are the base changes of one module.
* `DCAG.PresheafOfModules.isSheafFor_of_isIso_restrictionBaseChange`,
  `DCAG.PresheafOfModules.isSheafFor_of_cartesian`: the sheaf axiom for a presheaf of modules that
  is cartesian over the family, or cartesian.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u v r m

namespace DCAG.Sites

/-- Let `R ⟶ ∏ A i` be faithfully flat and `N` an `R`-module. A presheaf of sets with sections `N`
over `U`, `A i ⊗ N` over `V i` and `A i ⊗ A j ⊗ N` over the double overlaps, with the evident
restrictions, satisfies the sheaf axiom for the finite family `V i ⟶ U`. -/
theorem isSheafFor_of_finite_tensor_descent
    {C : Type*} [Category C] (F : Cᵒᵖ ⥤ Type*)
    {U : C} {I : Type*} [Finite I]
    (V : I → C) (f : ∀ i, V i ⟶ U)
    (W : I → I → C) (p : ∀ i j, W i j ⟶ V i) (q : ∀ i j, W i j ⟶ V j)
    (hpq : ∀ i j, p i j ≫ f i = q i j ≫ f j)
    (R : Type*) (A : I → Type*) (P : I → I → Type*) (N : Type*)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i j, CommRing (P i j)]
    [∀ i, Algebra R (A i)] [∀ i j, Algebra R (P i j)]
    [AddCommGroup N] [Module R N] [Module.FaithfullyFlat R (∀ i, A i)]
    (eP : ∀ i j, A i ⊗[R] A j ≃ₗ[R] P i j)
    (l : ∀ i j, A i →ₐ[R] P i j) (r : ∀ i j, A j →ₐ[R] P i j)
    (heP : ∀ i j a b, eP i j (a ⊗ₜ[R] b) = l i j a * r i j b)
    (e₀ : N ≃ F.obj (.op U))
    (e₁ : ∀ i, A i ⊗[R] N ≃ F.obj (.op (V i)))
    (e₂ : ∀ i j, P i j ⊗[R] N ≃ F.obj (.op (W i j)))
    (h₀ : ∀ i n, F.map (f i).op (e₀ n) = e₁ i ((1 : A i) ⊗ₜ[R] n))
    (h₁ : ∀ i j x, F.map (p i j).op (e₁ i x) =
      e₂ i j (TensorProduct.map (l i j).toLinearMap LinearMap.id x))
    (h₂ : ∀ i j x, F.map (q i j).op (e₁ j x) =
      e₂ i j (TensorProduct.map (r i j).toLinearMap LinearMap.id x)) :
    Presieve.IsSheafFor F (Presieve.ofArrows V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  let y := fun i => (e₁ i).symm (x i)
  have hy (i j : I) :
      TensorProduct.map (l i j).toLinearMap LinearMap.id (y i) =
      TensorProduct.map (r i j).toLinearMap LinearMap.id (y j) := by
    apply (e₂ i j).injective
    rw [← h₁, ← h₂]
    simpa [y] using hx i j (W i j) (p i j) (q i j) (hpq i j)
  obtain ⟨n, hn, hn_unique⟩ :=
    Module.Descent.existsUnique_forall_tmul_one_eq R I A N P eP l r heP y hy
  refine ⟨e₀ n, fun i => ?_, fun z hz => ?_⟩
  · rw [h₀, hn]
    exact (e₁ i).apply_symm_apply _
  · have hzn : e₀.symm z = n := hn_unique _ (fun i => (e₁ i).injective (by
      rw [← h₀, Equiv.apply_symm_apply, hz]
      exact ((e₁ i).apply_symm_apply _).symm))
    simpa using congrArg e₀ hzn

end DCAG.Sites

namespace DCAG.PresheafOfModules

/-- For a presheaf of modules `M` that is cartesian over `f : X ⟶ Y` and over `f ≫ s`, the
restriction along `s : Y ⟶ Z` corresponds to the map `φ ⊗ id`, where `φ` is the restriction of the
rings. -/
private theorem map_restrictionTensorEquiv {C : Type u} [Category.{v} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{r}} (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y Z : Cᵒᵖ} {f : X ⟶ Y} {s : Y ⟶ Z} {g : X ⟶ Z} (hs : f ≫ s = g)
    [IsIso (restrictionBaseChange M f)] [IsIso (restrictionBaseChange M g)]
    {a : R.obj X ⟶ R.obj Y} (ha : R.map f = a) {b : R.obj X ⟶ R.obj Z} (hb : R.map g = b) :
    letI : Algebra (R.obj X) (R.obj Y) := a.hom.toAlgebra
    letI : Algebra (R.obj X) (R.obj Z) := b.hom.toAlgebra
    ∀ (φ : R.obj Y →ₐ[R.obj X] R.obj Z), (∀ z, φ z = (R.map s).hom z) →
      ∀ x : R.obj Y ⊗[R.obj X] M.obj X, M.map s (restrictionTensorEquiv M f a ha x) =
        restrictionTensorEquiv M g b hb (TensorProduct.map φ.toLinearMap LinearMap.id x) := by
  subst hs
  let _ : Algebra (R.obj X) (R.obj Y) := a.hom.toAlgebra
  let _ : Algebra (R.obj X) (R.obj Z) := b.hom.toAlgebra
  intro φ hφ x
  induction x using TensorProduct.inductionOn with
  | tmul c n =>
    have h : M.map s (c • M.map f n) = (R.map s).hom c • M.map s (M.map f n) := M.map_smul _ _ _
    refine (congrArg (M.map s) (restrictionTensorEquiv_tmul M f a ha c n)).trans (h.trans ?_)
    refine Eq.trans ?_ (restrictionTensorEquiv_tmul M (f ≫ s) b hb (φ c) n).symm
    exact congrArg₂ (fun (t : R.obj Z) (m : M.obj Z) ↦ t • m) (hφ c).symm
      (M.map_comp_apply f s n).symm
  | add x y hx hy =>
    rw [restrictionTensorEquiv_add M f a ha x y, map_add, map_add, hx, hy]
    exact (restrictionTensorEquiv_add M (f ≫ s) b hb _ _).symm

/-- A morphism of commutative rings `g : A ⟶ B` as a morphism of algebras over `K`, which acts on
`A` through `f` and on `B` through `h = f ≫ g`. -/
private def algHomOfComp {K A B : CommRingCat.{r}} (f : K ⟶ A) (g : A ⟶ B) (h : K ⟶ B)
    (w : f ≫ g = h) :
    letI := f.hom.toAlgebra
    letI := h.hom.toAlgebra
    A →ₐ[K] B :=
  letI := f.hom.toAlgebra
  letI := h.hom.toAlgebra
  { g.hom with commutes' := fun x ↦ ConcreteCategory.congr_hom w x }

/-- Let `V i ⟶ U` be a finite family with `R(U) ⟶ ∏ R(V i)` faithfully flat, whose double overlaps
are pushouts of rings. A presheaf of `R`-modules that is cartesian over the morphisms from the `V i`
and from the double overlaps to `U` satisfies the sheaf axiom for this family. -/
theorem isSheafFor_of_isIso_restrictionBaseChange
    {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{r})
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {U : C} {I : Type*} [Finite I]
    (V : I → C) (f : ∀ i, V i ⟶ U)
    (W : I → I → C) (p : ∀ i j, W i j ⟶ V i) (q : ∀ i j, W i j ⟶ V j)
    (hpq : ∀ i j, p i j ≫ f i = q i j ≫ f j)
    (hff : (RingHom.pi (fun i => (R.map (f i).op).hom)).FaithfullyFlat)
    (hpo : ∀ i j, IsPushout (R.map (f i).op) (R.map (f j).op)
      (R.map (p i j).op) (R.map (q i j).op))
    (hMf : ∀ i, IsIso (restrictionBaseChange M (f i).op))
    (hMpf : ∀ i j, IsIso (restrictionBaseChange M (p i j ≫ f i).op)) :
    Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) (Presieve.ofArrows V f) := by
  have _ (i : I) : IsIso (restrictionBaseChange M (f i).op) := hMf i
  have _ (i j : I) : IsIso (restrictionBaseChange M (p i j ≫ f i).op) := hMpf i j
  let R₀ := R.obj (.op U)
  let A (i : I) := R.obj (.op (V i))
  let P (i j : I) := R.obj (.op (W i j))
  let a (i : I) := R.map (f i).op
  let b (i j : I) := R.map (f i).op ≫ R.map (p i j).op
  let _ (i : I) : Algebra R₀ (A i) := (a i).hom.toAlgebra
  let _ (i j : I) : Algebra R₀ (P i j) := (b i j).hom.toAlgebra
  have _ : Module.FaithfullyFlat R₀ (∀ i, A i) := hff
  let l (i j : I) : A i →ₐ[R₀] P i j :=
    algHomOfComp (a i) (R.map (p i j).op) (b i j) rfl
  let r' (i j : I) : A j →ₐ[R₀] P i j :=
    algHomOfComp (a j) (R.map (q i j).op) (b i j) (hpo i j).w.symm
  let eP (i j : I) : A i ⊗[R₀] A j ≃ₗ[R₀] P i j :=
    CommRingCat.pushoutTensorLinearEquiv _ _ _ _ _ _ _ _ (hpo i j)
  let e₁ (i : I) : A i ⊗[R₀] M.obj (.op U) ≃ M.obj (.op (V i)) :=
    restrictionTensorEquiv M (f i).op (a i) rfl
  let e₂ (i j : I) : P i j ⊗[R₀] M.obj (.op U) ≃ M.obj (.op (W i j)) :=
    restrictionTensorEquiv M (p i j ≫ f i).op (b i j) (by simp [b])
  apply DCAG.Sites.isSheafFor_of_finite_tensor_descent _ V f W p q hpq R₀ (fun i => A i)
    (fun i j => P i j) (M.obj (.op U)) eP l r'
    (fun i j ↦ CommRingCat.pushoutTensorLinearEquiv_tmul _ _ _ _ _ _ _ _ (hpo i j))
    (Equiv.refl _) e₁ e₂
  · exact fun i n ↦ ((restrictionTensorEquiv_tmul M (f i).op (a i) rfl 1 n).trans
      (one_smul _ _)).symm
  · exact fun i j x ↦ map_restrictionTensorEquiv M (f := (f i).op)
      (g := (p i j ≫ f i).op) rfl rfl (by simp [b]) (l i j) (fun _ ↦ rfl) x
  · exact fun i j x ↦ map_restrictionTensorEquiv M (f := (f j).op)
      (congrArg Quiver.Hom.op (hpq i j).symm) rfl (by simp [b]) (r' i j) (fun _ ↦ rfl) x

/-- A cartesian presheaf of `R`-modules satisfies the sheaf axiom for a finite family `V i ⟶ U` with
`R(U) ⟶ ∏ R(V i)` faithfully flat whose double overlaps are pushouts of rings. -/
theorem isSheafFor_of_cartesian
    {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{r})
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {U : C} {I : Type*} [Finite I]
    (V : I → C) (f : ∀ i, V i ⟶ U)
    (W : I → I → C) (p : ∀ i j, W i j ⟶ V i) (q : ∀ i j, W i j ⟶ V j)
    (hpq : ∀ i j, p i j ≫ f i = q i j ≫ f j)
    (hff : (RingHom.pi (fun i => (R.map (f i).op).hom)).FaithfullyFlat)
    (hpo : ∀ i j, IsPushout (R.map (f i).op) (R.map (f j).op)
      (R.map (p i j).op) (R.map (q i j).op))
    (hM : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), IsIso (restrictionBaseChange M g)) :
    Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) (Presieve.ofArrows V f) :=
  isSheafFor_of_isIso_restrictionBaseChange R M V f W p q hpq hff hpo (fun _ => hM _)
    (fun _ _ => hM _)

end DCAG.PresheafOfModules

end
