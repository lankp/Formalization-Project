/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/KInjectiveProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Products in a derived category by K-injective resolutions

Let `A` be an abelian category with products indexed by a type `T` in which every complex has a
quasi-isomorphism to a K-injective one. Then the derived category of `A` has products indexed by
`T`. The products of `A` need not be exact. So the statement applies to sheaves of modules on a
site.

## Main results

* `DCAG.KInjectiveProducts.hasProductsOfShape_derivedCategory_of_exists_quasiIso_isKInjective`: the
  statement above.
* `DCAG.KInjectiveProducts.hasProductsOfShape_derivedCategory_sheafOfModules`: the derived category
  of sheaves of modules on a site has countable products.

## Implementation notes

`DCAG.DerivedProducts.hasProductsOfShape_derivedCategory` has the same conclusion for exact
products. That the product of K-injective complexes is one in the derived category is a private
lemma of `Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits`, which is used by
`import all`.

## References

* [Stacks Project, Tag 0BK6](https://stacks.math.columbia.edu/tag/0BK6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

universe w' w r v u

namespace DCAG.KInjectiveProducts

/-- Let `A` be an abelian category with products indexed by `T` in which every complex has a
quasi-isomorphism to a K-injective one. Then the derived category of `A` has products indexed by
`T`. -/
theorem hasProductsOfShape_derivedCategory_of_exists_quasiIso_isKInjective
    {A : Type u} [Category.{v} A] [Abelian A] {T : Type} [HasProductsOfShape T A]
    [HasDerivedCategory.{w} A]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    HasProductsOfShape T (DerivedCategory A) := by
  refine ⟨fun X ↦ ?_⟩
  choose I f hI hf using fun n : T ↦ hres (DerivedCategory.Q.objPreimage (X.obj ⟨n⟩))
  have hiso (n : T) : IsIso (DerivedCategory.Q.map (f n)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A (f n)).2 (hf n)
  have e (n : T) : DerivedCategory.Q.obj (I n) ≅ X.obj ⟨n⟩ :=
    (asIso (DerivedCategory.Q.map (f n))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso (X.obj ⟨n⟩)
  have : HasProduct fun n : T ↦ DerivedCategory.Q.obj (I n) :=
    HasLimit.mk ⟨_, DCAG.Injectives.KInjectiveProduct.productDerivedIsLimit I hI⟩
  have e' : Discrete.functor (fun n : T ↦ DerivedCategory.Q.obj (I n)) ≅ X :=
    Discrete.natIso fun n ↦ e n.as
  exact hasLimit_of_iso e'

/-- The derived category of sheaves of modules on a site has countable products. -/
theorem hasProductsOfShape_derivedCategory_sheafOfModules
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (O : Sheaf J RingCat.{r})
    [HasDerivedCategory.{w'} (SheafOfModules.{max u v r w} O)] :
    HasProductsOfShape ℕ (DerivedCategory (SheafOfModules.{max u v r w} O)) := by
  exact hasProductsOfShape_derivedCategory_of_exists_quasiIso_isKInjective
    (exists_quasiIso_isKInjective_sheafOfModules.{u, v, r, max u v r w, max u v r w} O)

end DCAG.KInjectiveProducts
