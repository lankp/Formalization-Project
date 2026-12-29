/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/Decomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryBounded
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction

/-!
# Sibling functors and orthogonal decompositions of an abelian category

Let `A` be an abelian category which is the orthogonal sum of finitely many full subcategories
`A_i`: every object is a finite biproduct of objects of the pieces, and there are no nonzero
morphisms between objects of two different pieces. If each piece either has enough negative
objects or has all its objects projective, then sibling exact functors out of `D^b(A)`, the
first fully faithful, are isomorphic.

This is the reduction step of the proof of [Stacks, Tag 0G0C], which decomposes `X` into its
connected components and treats the components of dimension zero and of positive dimension
separately ("Details omitted" in the source). The positive-dimensional pieces are handled by
[Stacks, Tag 0FZW] (`AlgebraicGeometry.iso_of_areSiblings_of_fullyFaithful`), the
zero-dimensional ones by `AlgebraicGeometry.nonempty_iso_of_restrictionIso_of_projective`.

## The construction

Each piece `A_i` is closed under subobjects, quotients and finite products, so it is an abelian
category, and the projection `r_i : A ⥤ A_i` onto the `i`-th summand is both left and right
adjoint to the inclusion `ι_i`, with `r_i ι_i ≅ 𝟭`. Hence `ι_i` and `r_i` are exact, the derived
functor of `ι_i` is fully faithful (its derived adjunction has invertible unit), and the derived
functors of the projections `𝟭 ⟶ ι_i r_i` and inclusions `ι_i r_i ⟶ 𝟭` satisfy on `D^b(A)` the
same relations as on `A`: they sum to the identity and are orthogonal idempotents. The two
siblings, restricted along `D^b(A_i) ⥤ D^b(A)`, are siblings out of `D^b(A_i)`, so they are
isomorphic there; and isomorphisms on the images of the `ι_i r_i` glue, along the relations, to
an isomorphism `F ≅ F'` (`AlgebraicGeometry.nonempty_iso_of_sum_eq_id`).

## References

* [Stacks Project, Tag 0G0C](https://stacks.math.columbia.edu/tag/0G0C)
* [Stacks Project, Tag 0FZW](https://stacks.math.columbia.edu/tag/0FZW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v v' u u'

/-! ### Additivity of the derived form of a natural transformation -/

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The action of an exact functor on bounded derived categories, followed by the inclusion of
`D^b`, is the inclusion of `D^b` followed by the action on unbounded derived categories. -/
def mapDerivedCategoryBoundedCompιIso :
    F.mapDerivedCategoryBounded ⋙ DerivedCategory.Bounded.ι ≅
      DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory :=
  Iso.refl _

/-- The action of an exact functor on bounded derived categories commutes with the shift: it does
so after composition with the fully faithful inclusion of `D^b`, where it becomes the action on
unbounded derived categories. -/
noncomputable instance commShift_mapDerivedCategoryBounded :
    F.mapDerivedCategoryBounded.CommShift ℤ :=
  Functor.CommShift.ofComp F.mapDerivedCategoryBoundedCompιIso ℤ

/-- The isomorphism `mapDerivedCategoryBoundedCompιIso` commutes with the shifts. -/
instance natTransCommShift_mapDerivedCategoryBoundedCompιIso :
    NatTrans.CommShift F.mapDerivedCategoryBoundedCompιIso.hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The action of an exact functor on bounded derived categories is a triangulated functor. -/
instance isTriangulated_mapDerivedCategoryBounded : F.mapDerivedCategoryBounded.IsTriangulated :=
  (Functor.isTriangulated_iff_comp_right F.mapDerivedCategoryBoundedCompιIso).2 inferInstance

end CategoryTheory.Functor

namespace AlgebraicGeometry

/-! ### Orthogonal decompositions of an abelian category -/

open scoped ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts

-- `CategoryTheory.catToReflQuiver` is a second instance path from `Category` to `Quiver`; when it
-- is the one chosen for the `⟶` in the types of `proj` and `incl`, rewriting with them fails.
attribute [-instance] CategoryTheory.catToReflQuiver

end AlgebraicGeometry

end
