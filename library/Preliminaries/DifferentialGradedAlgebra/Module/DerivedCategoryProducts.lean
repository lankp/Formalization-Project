/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; rewritten; general universes
-/
module

import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.IsQuasiIsomorphism
public import Preliminaries.DifferentialGradedAlgebra.Module.Product
import Preliminaries.DerivedCategories.DerivedCategory.Products
import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
import Preliminaries.Tags.StacksAttribute

/-!
# Products in the derived category of a differential graded algebra

The product of differential graded modules is their product in the homotopy category `K(A)` and in
the derived category `D(A, d)`.

## Main results

* `DifferentialGradedModule.isQuasiIsomorphism_productMap`: a product of quasi-isomorphisms is a
  quasi-isomorphism.
* `DifferentialGradedModule.isLimitToHomotopyCategoryProduct`: the product in `K(A)`.
* `DifferentialGradedModule.derivedCategoryQ_preservesProducts`: the functor to `D(A, d)` preserves
  products.

## References

* [Stacks Project, Tag 09JR](https://stacks.math.columbia.edu/tag/09JR)
* [Stacks Project, Tag 09QI](https://stacks.math.columbia.edu/tag/09QI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w t

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R} {ι : Type t}

section ProductMap

variable {M N : ι → DifferentialGradedModule.{u, v, max t w} A}

/-- The product `∏ᵢ Mᵢ ⟶ ∏ᵢ Nᵢ` of homomorphisms `Mᵢ ⟶ Nᵢ`. -/
noncomputable def productMap (f : ∀ i, M i ⟶ N i) : product M ⟶ product N :=
  product.lift N fun i ↦ product.π M i ≫ f i

/-- The `i`-th component of `productMap f` is `f i`. -/
@[reassoc (attr := simp)] theorem productMap_comp_π (f : ∀ i, M i ⟶ N i) (i : ι) :
    productMap f ≫ product.π N i = product.π M i ≫ f i :=
  product.π_lift N _ i

/-- A product of quasi-isomorphisms is a quasi-isomorphism. -/
theorem isQuasiIsomorphism_productMap (f : ∀ i, M i ⟶ N i) (hf : ∀ i, IsQuasiIsomorphism (f i)) :
    IsQuasiIsomorphism (productMap f) := by
  refine fun n ↦ ⟨fun y hy hdy ↦ ?_, fun y hy hdy ⟨z, hz, hzy⟩ ↦ ?_⟩
  · choose x hx hdx z hz hzy using fun i ↦ (hf i n).1 _ ((product.mem_grading_iff N y).1 hy i)
      (((product.π N i).toFun_d_apply y).symm.trans (by rw [hdy, map_zero]))
    obtain ⟨X, hX, hXx⟩ := product.exists_mem_grading M n x hx
    obtain ⟨Z, hZ, hZz⟩ := product.exists_mem_grading N (n - 1) z hz
    refine ⟨X, hX, product.eq_zero_of_π_eq_zero M _ fun i ↦ ?_, Z, hZ, product.eq_of_π_eq N fun i ↦
      ?_⟩
    · rw [Hom.toFun_d_apply, hXx, hdx]
    · rw [Hom.toFun_d_apply, hZz, hzy, map_sub, ← hXx i]
      exact congrArg (_ - ·) (LinearMap.congr_fun
        (congrArg Hom.toFun (productMap_comp_π f i)) X).symm
  · choose x hx hxy using fun i ↦ (hf i n).2 _ ((product.mem_grading_iff M y).1 hy i)
      (((product.π M i).toFun_d_apply y).symm.trans (by rw [hdy, map_zero]))
      ⟨_, (product.mem_grading_iff N z).1 hz i,
        ((product.π N i).toFun_d_apply z).symm.trans (congrArg (product.π N i).toFun hzy)⟩
    obtain ⟨X, hX, hXx⟩ := product.exists_mem_grading M (n - 1) x hx
    exact ⟨X, hX, product.eq_of_π_eq M fun i ↦ by rw [Hom.toFun_d_apply, hXx, hxy]⟩

end ProductMap

variable (f : ι → DifferentialGradedModule.{u, v, max t w} A)

/-- Two homomorphisms to a product are homotopic if their components are. -/
theorem homotopic_of_π_homotopic {T : DifferentialGradedModule.{u, v, max t w} A}
    {a b : T ⟶ product f}
    (h : ∀ i, Homotopic (a ≫ product.π f i) (b ≫ product.π f i)) : Homotopic a b := by
  replace h i := (h i).some
  let E (i : ι) : Submodule (MulOpposite A.A) (T.M × (product f).M) := LinearMap.eqLocus
    ((Hom.toGradedHom (product.π f i)).opLinearMap ∘ₗ LinearMap.snd _ _ _)
    ((h i).toLinearMap ∘ₗ LinearMap.fst _ _ _)
  have hΓ (x : T.M) (z : (product f).M) :
      (x, z) ∈ ⨅ i, E i ↔ ∀ i, (product.π f i).toFun z = (h i).toLinearMap x :=
    Submodule.mem_iInf E
  obtain ⟨H, hH, hHΓ⟩ := exists_linearMap_mem (⨅ i, E i)
    (fun z hz ↦ product.eq_zero_of_π_eq_zero f z fun i ↦ ((hΓ 0 z).1 hz i).trans (map_zero _))
    fun n x hx ↦ (product.exists_mem_grading f (n - 1) _ fun i ↦ (h i).map_grading n x hx).imp
      fun z hz ↦ ⟨hz.1, (hΓ x z).2 hz.2⟩
  refine ⟨⟨H, hH, fun x ↦ product.eq_of_π_eq f fun i ↦ ?_⟩⟩
  rw [map_sub, map_add, Hom.toFun_d_apply, (hΓ _ _).1 (hHΓ _), (hΓ _ _).1 (hHΓ _)]
  exact (h i).homotopy_eq x

/-- The product of differential graded modules is their product in `K(A)`. -/
@[stacks 09JR "products"]
noncomputable def isLimitToHomotopyCategoryProduct :
    IsLimit ((toHomotopyCategory A).mapCone (Fan.mk (product f) (product.π f))) := by
  refine IsLimit.ofExistsUnique fun s ↦ ?_
  choose g hg using fun i ↦ (toHomotopyCategory A).map_surjective (X := s.pt.as) (Y := f i)
    (s.π.app ⟨i⟩)
  have h (i : ι) : (toHomotopyCategory A).map (product.lift f g) ≫ (toHomotopyCategory A).map
    (product.π f i) =
      s.π.app ⟨i⟩ :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ (product.π_lift f g i)).trans (hg i))
  refine ⟨(toHomotopyCategory A).map (product.lift f g), fun ⟨i⟩ ↦ h i, fun m hm ↦ ?_⟩
  obtain ⟨m, rfl⟩ := (toHomotopyCategory A).map_surjective (X := s.pt.as) (Y := product f) m
  exact toHomotopyCategory_map_eq_iff _ _ |>.2 (homotopic_of_π_homotopic f fun i ↦
    (toHomotopyCategory_map_eq_iff _ _).1 ((Functor.map_comp _ _ _).trans
      ((hm ⟨i⟩).trans ((h i).symm.trans (Functor.map_comp _ _ _).symm))))

/-- The functor from differential graded modules to `K(A)` preserves products. -/
instance toHomotopyCategory_preservesProducts :
    PreservesLimitsOfShape (Discrete ι) (toHomotopyCategory.{u, v, max t w} A) :=
  have (F : ι → DifferentialGradedModule.{u, v, max t w} A) :
      PreservesLimit (Discrete.functor F) (toHomotopyCategory A) :=
    preservesLimit_of_preserves_limit_cone (product.isLimit F)
      (isLimitToHomotopyCategoryProduct F)
  preservesLimitsOfShape_of_discrete _

/-- The homotopy category `K(A)` has products. -/
instance hasProducts_homotopyCategory :
    HasProductsOfShape ι (HomotopyCategory.{u, v, max t w} A) where
  has_limit F := by
    have : HasLimit (Discrete.functor fun i ↦ (F.obj ⟨i⟩).as) := ⟨⟨_, product.isLimit _⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor (fun i ↦ (F.obj ⟨i⟩).as) ⋙ toHomotopyCategory A)
      (Discrete.natIso fun i ↦ Iso.refl (F.obj i))

/-- Products of quasi-isomorphisms in `K(A)` are quasi-isomorphisms. -/
instance quasiIsomorphisms_isStableUnderProductsOfShape :
    (quasiIsomorphisms.{u, v, max t w} A).IsStableUnderProductsOfShape ι := by
  refine MorphismProperty.IsStableUnderProductsOfShape.mk _ _ fun X Y _ _ f hf ↦ ?_
  choose g hg using fun i ↦ (toHomotopyCategory A).map_surjective (X := (X i).as) (Y := (Y i).as)
    (f i)
  have hg' (i : ι) : IsQuasiIsomorphism (g i) := isQuasiIsomorphism_of_quasiIso _
    ((quasiIsomorphisms_map_iff A (g i)).1 ((hg i).symm ▸ hf i))
  let l (Z : ι → HomotopyCategory.{u, v, max t w} A) :=
    isLimitMapConeFanMkEquiv (toHomotopyCategory A) _ _
      (isLimitToHomotopyCategoryProduct.{u, v, w, t} fun i ↦ (Z i).as)
  let e (Z : ι → HomotopyCategory.{u, v, max t w} A) :
      (toHomotopyCategory A).obj (product fun i ↦ (Z i).as) ≅ ∏ᶜ Z :=
    (l Z).conePointUniqueUpToIso (limit.isLimit (Discrete.functor Z))
  have he (Z : ι → HomotopyCategory.{u, v, max t w} A) (i : ι) :
      (e Z).hom ≫ Pi.π Z i = (toHomotopyCategory A).map (product.π (fun i ↦ (Z i).as) i) :=
    (l Z).conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor Z)) ⟨i⟩
  refine ((quasiIsomorphisms A).arrow_mk_iso_iff (Arrow.isoMk (e X) (e Y) ?_)).1
    ((quasiIsomorphisms_map_iff A (productMap g)).2
      (quasiIso_of_isQuasiIsomorphism _ (isQuasiIsomorphism_productMap g hg')))
  refine Pi.hom_ext _ _ fun i ↦ ?_
  have h : (toHomotopyCategory A).map (productMap g) ≫ (toHomotopyCategory A).map (product.π _ i) =
      (toHomotopyCategory A).map (product.π _ i) ≫ f i :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ (productMap_comp_π g i)).trans
      ((Functor.map_comp _ _ _).trans (congrArg _ (hg i))))
  exact (Category.assoc _ _ _).trans ((congrArg _ (Pi.map_π f i)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f i) (he X i)).trans
      (h.symm.trans ((congrArg _ (he Y i).symm).trans (Category.assoc _ _ _).symm)))))

/-- The functor from differential graded modules to `D(A, d)` preserves products. -/
@[stacks 09QI "products"]
instance derivedCategoryQ_preservesProducts (A : DifferentialGradedAlgebra.{u, v} R) (ι : Type t) :
    PreservesLimitsOfShape (Discrete ι)
      (toHomotopyCategory.{u, v, max t w} A ⋙ (quasiIsomorphisms A).Q) :=
  have : PreservesLimitsOfShape (Discrete ι) (quasiIsomorphisms.{u, v, max t w} A).Q :=
    CategoryTheory.Localization.preservesProductsOfShape_of_hasLeftCalculusOfFractions
      _ (quasiIsomorphisms A) ι
  comp_preservesLimitsOfShape _ _

end DifferentialGradedModule
