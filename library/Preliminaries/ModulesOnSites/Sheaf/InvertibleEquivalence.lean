/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive

/-!
# Invertible sheaves of modules and inverses for the tensor product

A sheaf of modules `L` on a ringed site is invertible if the functor `L ⊗ -` is an equivalence.

## Main results

* `DCAG.SheafOfModules.isInvertible_iff_monoidalIsInvertible`: `L` is invertible if and only if
  there is a sheaf of modules `M` with `L ⊗ M` isomorphic to the structure sheaf.
* `DCAG.SheafOfModules.isFlat_of_isInvertible_ringedSite`: an invertible sheaf of modules is flat.

## References

* [The Stacks Project, Tag 0FFM](https://stacks.math.columbia.edu/tag/0FFM) — the equivalent
  characterizations of an invertible object of a monoidal category.
* [The Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN) — invertible objects of
  a monoidal category.
* [The Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS) — invertible sheaves of
  modules.
* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [The Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N) — an invertible sheaf of
  modules on a ringed site is flat of finite presentation.
* [The Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER) — flatness of a sheaf of
  modules on a site.
-/

@[expose] public section

open CategoryTheory

open scoped MonoidalCategory

universe v u w

namespace CategoryTheory.MonoidalCategory

section

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D]

/-- The image under a monoidal functor of an inverse for the tensor product. -/
noncomputable def HasInverse.map (F : C ⥤ D) [F.Monoidal] {X : C} (h : HasInverse X) :
    HasInverse (F.obj X) where
  inv := F.obj h.inv
  isoLeft :=
    Functor.Monoidal.μIso F X h.inv ≪≫ F.mapIso h.isoLeft ≪≫ (Functor.Monoidal.εIso F).symm
  isoRight :=
    Functor.Monoidal.μIso F h.inv X ≪≫ F.mapIso h.isoRight ≪≫ (Functor.Monoidal.εIso F).symm

/-- A monoidal functor sends invertible objects to invertible objects. -/
theorem IsInvertible.map (F : C ⥤ D) [F.Monoidal] {X : C} (h : IsInvertible X) :
    IsInvertible (F.obj X) :=
  Nonempty.elim h fun hX => ⟨hX.map F⟩

/-- In a braided monoidal category a one-sided tensor inverse is automatically two-sided: the
braiding turns `X ⊗ X' ≅ 𝟙` into `X' ⊗ X ≅ 𝟙`. -/
noncomputable def HasInverse.ofBraided [BraidedCategory C] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    HasInverse X where
  inv := Y
  isoLeft := e
  isoRight := β_ Y X ≪≫ e

/-- In a braided monoidal category, an object with a one-sided tensor inverse is invertible. -/
theorem isInvertible_of_tensorIsoUnit [BraidedCategory C] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    IsInvertible X :=
  ⟨HasInverse.ofBraided e⟩

end

end CategoryTheory.MonoidalCategory

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory braidedCategory

/-- The tensor functor `N ↦ (L.val ⊗ N.val)^#` of `DCAG.SheafOfModules.Tensor.sheafTensor` is the
left-tensoring functor `N ↦ L ⊗ N` of the monoidal structure on sheaves of modules. -/
noncomputable def tensorLeftFunctorIsoTensorLeft
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj L ≅
      (MonoidalCategory.tensorLeft L :) :=
  tensorLeftFunctorIsoTensorLeftSheafifyFunctor 𝒪 h𝒪 L ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.forget
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (Functor.Monoidal.commTensorLeft (sheafifyFunctor 𝒪 h𝒪) L.val).symm ≪≫
    Functor.isoWhiskerRight (forgetSheafifyIso 𝒪 h𝒪)
      (MonoidalCategory.tensorLeft ((sheafifyFunctor 𝒪 h𝒪).obj L.val)) ≪≫
    (MonoidalCategory.curriedTensor
      (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))).mapIso
        (sheafifyValIso 𝒪 h𝒪 L)

/-- Tensoring on the left by `L` is an equivalence if and only if the tensor functor
`N ↦ (L.val ⊗ N.val)^#` is. -/
theorem isEquivalence_tensorLeft_iff
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (MonoidalCategory.tensorLeft L).IsEquivalence ↔
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj
          L).IsEquivalence :=
  Functor.isEquivalence_iff_of_iso (tensorLeftFunctorIsoTensorLeft 𝒪 h𝒪 L).symm

/-- A sheaf of modules with a two-sided tensor inverse is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`, that is, tensoring by it is an equivalence of the category of
sheaves of modules. -/
theorem isInvertible_of_hasInverse
    {L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (h : MonoidalCategory.HasInverse L) : IsInvertible 𝒪 h𝒪 L :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence 𝒪 h𝒪 L).mpr
    ((isEquivalence_tensorLeft_iff 𝒪 h𝒪 L).mp h.tensorLeftEquivalence.isEquivalence_functor)

/-- A sheaf of modules which is invertible in the sense of
`CategoryTheory.MonoidalCategory.IsInvertible` is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`. -/
theorem isInvertible_of_monoidalIsInvertible
    {L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (h : MonoidalCategory.IsInvertible L) : IsInvertible 𝒪 h𝒪 L :=
  Nonempty.elim h (isInvertible_of_hasInverse 𝒪 h𝒪)

/-- An invertible sheaf of modules has a two-sided tensor inverse. -/
noncomputable def hasInverseOfIsInvertible
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      [IsInvertible 𝒪 h𝒪 L] :
    MonoidalCategory.HasInverse L :=
  have : (MonoidalCategory.tensorLeft L).IsEquivalence :=
    (isEquivalence_tensorLeft_iff 𝒪 h𝒪 L).mpr inferInstance
  MonoidalCategory.hasInverseOfTensorLeftIsEquivalence

/-- The two forms of invertibility of a sheaf of modules agree: having a two-sided tensor
inverse is the same as tensoring by it being an equivalence. -/
theorem isInvertible_iff_monoidalIsInvertible
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    IsInvertible 𝒪 h𝒪 L ↔ MonoidalCategory.IsInvertible L :=
  ⟨fun _ => ⟨hasInverseOfIsInvertible 𝒪 h𝒪 L⟩, isInvertible_of_monoidalIsInvertible 𝒪 h𝒪⟩

section Flat

variable (O : Sheaf J CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O.obj))

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

/-- The tensor functors `G ↦ (G ⊗_O L)^#` and `G ↦ (L ⊗_O G)^#` are isomorphic, through the
braiding of the symmetric monoidal structure on presheaves of modules. -/
noncomputable def sheafTensorRightIsoTensorLeftFunctor
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O.obj hO)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj L ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor O).obj L :=
  Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight
      (FlatCoproduct.tensorRightIso O.obj L.val ≪≫
        (BraidedCategory.tensorLeftIsoTensorRight L.val).symm) _)

/-- An invertible sheaf of modules on a ringed site is flat. -/
@[stacks 0B8N "(a), the flatness half"]
theorem isFlat_of_isInvertible_ringedSite
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O.obj hO))
    (hL : IsInvertible O.obj hO L) :
    AlgebraicGeometry.SheafOfModules.IsFlat (O := O) L := by
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj L).IsEquivalence :=
    (isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ L).mp hL
  exact (exactFunctor _ _).prop_of_iso (sheafTensorRightIsoTensorLeftFunctor O hO L).symm
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)

end Flat

end DCAG.SheafOfModules

end
