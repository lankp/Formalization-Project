/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Continuous/CoveringPullbacks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Fibre products of coverings and functors of slices

Let `u : C ⥤ D` be a functor and `U` an object of `C`. The product of objects `V_i ⟶ U` of `C/U`
is their fibre product over `U`. If the fibre products of the `V_i` with all objects over `U`
exist and `u` preserves them, then `Over.post u : C/U ⥤ D/u(U)` preserves the product.

## Main results

* `DCAG.Sites.hasProduct_over_fin`, `DCAG.Sites.preservesLimit_discrete_overPost_fin`: this
  statement for finite nonempty families.
* `DCAG.Sites.hasProduct_fibreProducts`, `DCAG.Sites.preservesLimit_fibreProducts_overPost`: the
  same for the fibre products `V_{i_0} ×_U … ×_U V_{i_n}` of a covering family.

## References

* [Stacks Project, Tag 00VH](https://stacks.math.columbia.edu/tag/00VH)
* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public section

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If the fibre product of `Y ⟶ U` and `Z ⟶ U` exists, then so does their product in `C/U`. -/
theorem hasBinaryProduct_over_of_hasPullback {U : C} (Y Z : Over U)
    (hpb : HasPullback Y.hom Z.hom) : HasBinaryProduct Y Z :=
  have := hpb
  HasLimit.mk ⟨pullbackConeEquivBinaryFan.functor.obj (pullback.cone Y.hom Z.hom),
    (pullback.isLimit _ _).pullbackConeEquivBinaryFanFunctor⟩

/-- If `u` preserves the fibre product of `Y ⟶ U` and `Z ⟶ U`, then `Over.post u` preserves their
product in `C/U`. -/
theorem preservesLimit_pair_overPost {U : C} (u : C ⥤ D) (Y Z : Over U)
    (hpb : HasPullback Y.hom Z.hom) (hpr : PreservesLimit (cospan Y.hom Z.hom) u) :
    PreservesLimit (pair Y Z) (Over.post u) := by
  have := hpb
  have := hpr
  refine preservesLimit_of_preserves_limit_cone
    ((pullback.isLimit Y.hom Z.hom).pullbackConeEquivBinaryFanFunctor) ?_
  refine (isLimitMapConeBinaryFanEquiv (Over.post u) _ _).symm ?_
  refine IsLimit.ofIsoLimit (IsLimit.pullbackConeEquivBinaryFanFunctor
      (isLimitOfHasPullbackOfPreservesLimit u Y.hom Z.hom)) (BinaryFan.ext ?_ ?_ ?_)
  · exact Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (u.map_comp _ _))
  · exact Over.OverMorphism.ext (Category.id_comp _).symm
  · exact Over.OverMorphism.ext (Category.id_comp _).symm

/-- A functor preserves products with one factor. -/
theorem preservesLimit_discrete_of_unique {β : Type*} [Unique β]
    {A : Type*} [Category A] {B : Type*} [Category B] (f : β → A) (F : A ⥤ B) :
    PreservesLimit (Discrete.functor f) F := by
  have : IsIso (Pi.π f default) := by
    rw [← productUniqueIso_hom]; infer_instance
  have : IsIso (Pi.π (fun j ↦ F.obj (f j)) default) := by
    rw [← productUniqueIso_hom]; infer_instance
  have : IsIso (piComparison F f ≫ Pi.π (fun j ↦ F.obj (f j)) default) := by
    rw [piComparison_comp_π]; infer_instance
  have : IsIso (piComparison F f) :=
    IsIso.of_isIso_comp_right (piComparison F f) (Pi.π (fun j ↦ F.obj (f j)) default)
  exact PreservesProduct.of_iso_comparison F f

/-- The product in `C/U` of the first member of a family with the product of the others exists if
the fibre products with the first member exist. -/
private theorem hasBinaryProduct_head_tail {U : C} {n : ℕ} (A : Fin (n + 2) → Over U)
    (_ : HasProduct fun i : Fin (n + 1) ↦ A i.succ)
    (h : ∀ (a : Fin (n + 2)) ⦃W : C⦄ (g : W ⟶ U), HasPullback (A a).hom g) :
    HasBinaryProduct (A 0) (∏ᶜ fun i : Fin (n + 1) ↦ A i.succ) :=
  hasBinaryProduct_over_of_hasPullback _ _ (h 0 _)

/-- If the fibre products over `U` with the members of a finite nonempty family of objects of `C/U`
exist, then so does the product of the family. -/
theorem hasProduct_over_fin {U : C} :
    ∀ (n : ℕ) (A : Fin (n + 1) → Over U),
      (∀ (a : Fin (n + 1)) ⦃W : C⦄ (g : W ⟶ U), HasPullback (A a).hom g) →
      HasProduct A := by
  intro n
  induction n with
  | zero =>
    intro A _
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact hasProduct_unique A
  | succ n ih =>
    intro A h
    have hprod : HasProduct (fun i : Fin (n + 1) ↦ A i.succ) :=
      ih _ (fun a _ g ↦ h a.succ g)
    have hbp := hasBinaryProduct_head_tail A hprod h
    have hP := prodIsProd (A 0) (∏ᶜ fun i : Fin (n + 1) ↦ A i.succ)
    exact HasLimit.mk ⟨_, extendFanIsLimit A (productIsProduct _) hP⟩

/-- If `u` preserves the fibre products over `U` with the members of a finite nonempty family of
objects of `C/U`, then `Over.post u` preserves the product of the family. -/
theorem preservesLimit_discrete_overPost_fin {U : C} (u : C ⥤ D) :
    ∀ (n : ℕ) (A : Fin (n + 1) → Over U)
      (_ : ∀ (a : Fin (n + 1)) ⦃W : C⦄ (g : W ⟶ U), HasPullback (A a).hom g)
      (_ : ∀ (a : Fin (n + 1)) ⦃W : C⦄ (g : W ⟶ U), PreservesLimit (cospan (A a).hom g) u),
      PreservesLimit (Discrete.functor A) (Over.post u) := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    exact preservesLimit_discrete_of_unique (β := Fin 1) A (Over.post u)
  | succ n ih =>
    intro A h hp
    have hprod : HasProduct (fun i : Fin (n + 1) ↦ A i.succ) :=
      hasProduct_over_fin n _ (fun a _ g ↦ h a.succ g)
    have hbp := hasBinaryProduct_head_tail A hprod h
    have ihP := ih _ (fun a _ g ↦ h a.succ g) (fun a _ g ↦ hp a.succ g)
    have hpair := preservesLimit_pair_overPost u (A 0) (∏ᶜ fun i : Fin (n + 1) ↦ A i.succ)
      (h 0 _) (hp 0 _)
    have hP := prodIsProd (A 0) (∏ᶜ fun i : Fin (n + 1) ↦ A i.succ)
    refine preservesLimit_of_preserves_limit_cone
      (extendFanIsLimit A (productIsProduct _) hP) ?_
    refine (isLimitMapConeFanMkEquiv (Over.post u) A _).symm ?_
    have t₁' := isLimitOfHasProductOfPreservesLimit (Over.post u)
      (fun i : Fin (n + 1) ↦ A i.succ)
    have t₂' := isLimitMapConeBinaryFanEquiv (Over.post u) _ _
      (isLimitOfPreserves (Over.post u) hP)
    refine IsLimit.ofIsoLimit (extendFanIsLimit (fun a ↦ (Over.post u).obj (A a)) t₁' t₂')
      (Cone.ext (Iso.refl _) ?_)
    rintro ⟨j⟩
    induction j using Fin.cases with
    | zero => exact (Category.id_comp _).symm
    | succ i =>
      exact Over.OverMorphism.ext ((u.map_comp _ _).symm.trans (Category.id_comp _).symm)

variable {U : C}

/-- If the fibre products over `U` with the members of a covering family exist, then so do the fibre
products `V_{i_0} ×_U … ×_U V_{i_n}`. -/
theorem hasProduct_fibreProducts (E : PreZeroHypercover.{w} U)
    (h : ∀ (j : E.I₀) ⦃W : C⦄ (g : W ⟶ U), HasPullback (E.f j) g)
    (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    HasProduct (fun a ↦ Over.mk (E.f (i a))) :=
  hasProduct_over_fin n _ (fun a _ g ↦ h (i a) g)

/-- If `u` preserves the fibre products over `U` with the members of a covering family, then
`Over.post u` preserves the fibre products `V_{i_0} ×_U … ×_U V_{i_n}`. -/
theorem preservesLimit_fibreProducts_overPost (u : C ⥤ D) (E : PreZeroHypercover.{w} U)
    (h : ∀ (j : E.I₀) ⦃W : C⦄ (g : W ⟶ U), HasPullback (E.f j) g)
    (hp : ∀ (j : E.I₀) ⦃W : C⦄ (g : W ⟶ U), PreservesLimit (cospan (E.f j) g) u)
    (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    PreservesLimit (Discrete.functor (fun a ↦ Over.mk (E.f (i a)))) (Over.post u) :=
  preservesLimit_discrete_overPost_fin u n _ (fun a _ g ↦ h (i a) g) (fun a _ g ↦ hp (i a) g)

end DCAG.Sites
