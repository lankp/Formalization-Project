/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/DerivedCategory/ProductsAndCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.Injectives.DerivedCategory.KInjectiveProducts
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# Products and coproducts in the derived category

Let `A` be a Grothendieck abelian category.

## Main results

* `DCAG.Injectives.derivedCategoryQ_preservesCoproducts`: coproducts in `D(A)` are computed
  termwise.
* `DCAG.Injectives.hasCoproducts_derivedCategory`: `D(A)` has coproducts.
* `DCAG.Injectives.hasProducts_derivedCategory`: `D(A)` has products.

## References

* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe z w' w v u

namespace DCAG.Injectives

/-- The functor from complexes to the derived category preserves coproducts. -/
@[stacks 07D9 "direct_sums_termwise"]
instance derivedCategoryQ_preservesCoproducts (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory A] [IsGrothendieckAbelian.{w} A] (I : Type w) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := A)) := by
  constructor
  intro F
  let K : I → CochainComplex A ℤ := fun i ↦ F.obj ⟨i⟩
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hc := (Functor.nonempty_isColimit_mapCofan_of_exists_map_bijective DerivedCategory.Qh
    (DerivedCategory.exists_map_bijective_Qh_of_exists_quasiIso_isKInjective A
      (fun M ↦ by
        obtain ⟨L, f, hL, hf⟩ := exists_quasiIso_isKInjective_of_isGrothendieckAbelian A M
        exact ⟨L, f, hf, hL⟩))
    (fun i ↦ q.map (Sigma.ι K i))
    (HomotopyCategory.isColimitQuotientCoproductCofan A K)).some
  have : PreservesColimit (Discrete.functor K) (q ⋙ DerivedCategory.Qh) :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv (q ⋙ DerivedCategory.Qh) K (Sigma.ι K)).symm hc)
  have : PreservesColimit (Discrete.functor K) (DerivedCategory.Q (C := A)) :=
    preservesColimit_of_natIso _ (DerivedCategory.quotientCompQhIso A)
  exact preservesColimit_of_iso_diagram
    (K₁ := Discrete.functor K) DerivedCategory.Q
    (Discrete.natIso (fun ⟨i⟩ ↦ Iso.refl _))

/-- The derived category of a Grothendieck abelian category has coproducts. -/
@[stacks 07D9 "direct_sums_exist"]
instance hasCoproducts_derivedCategory (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] [HasDerivedCategory.{z} A] :
    HasCoproducts.{w} (DerivedCategory A) := fun _ ↦ ⟨fun F ↦
  hasColimit_of_iso (F := Discrete.functor (fun i ↦
    DerivedCategory.Q.objPreimage (F.obj ⟨i⟩)) ⋙ DerivedCategory.Q)
    (Discrete.natIso (fun i ↦ (DerivedCategory.Q.objObjPreimageIso (F.obj i)).symm))⟩

/-- The derived category of a Grothendieck abelian category has products. -/
@[stacks 07D9 "products_exist"]
instance hasProducts_derivedCategory (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    [IsGrothendieckAbelian.{w} 𝒜] [HasDerivedCategory.{w'} 𝒜] :
    HasProducts.{w} (DerivedCategory 𝒜) := by
  refine fun I ↦ ⟨fun X ↦ ?_⟩
  let K (i : I) := (kInjectiveResolutionFunctor 𝒜).obj
    (DerivedCategory.Q.objPreimage (X.obj (Discrete.mk i)))
  have hp : HasProduct (fun i ↦ DerivedCategory.Q.obj (K i)) :=
    ⟨⟨_, Classical.choice <|
      isLimit_productFanInDerivedCategory K (fun i ↦ inferInstance)⟩⟩
  exact hasLimit_of_iso (show Discrete.functor (fun i : I ↦
    DerivedCategory.Q.obj (K i)) ≅ X from Discrete.natIso (fun i ↦
    ((asIso (DerivedCategory.Q.map ((kInjectiveResolutionInclusion 𝒜).app
      (DerivedCategory.Q.objPreimage (X.obj i))))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso (X.obj i))))

end DCAG.Injectives
