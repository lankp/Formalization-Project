/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorComplexLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SubcategoryLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization

/-!
# The derived category as a localization of the K-flat complexes

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories with enough K-flat complexes
in `B`.  Then `D(B)` is the localization of the category of K-flat complexes at the
quasi-isomorphisms.

## Main definitions

* `CochainComplex.KFlatBifunctor.kFlatComplexQuasiIso`: the quasi-isomorphisms between K-flat
  complexes, as a morphism property of the full subcategory
  `CochainComplex.KFlatBifunctor.kFlatComplexes F` of K-flat complexes.

## Main results

* `CochainComplex.KFlatBifunctor.kFlatComplexQ_isLocalization`: `D(B)` is the localization of
  the K-flat complexes at the quasi-isomorphisms between them.  So a bifunctor on K-flat
  complexes inverting those quasi-isomorphisms descends to `D(B)`, and a pair of such descents
  of one bifunctor are isomorphic.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The quasi-isomorphisms between K-flat complexes of objects of `B`. -/
abbrev kFlatComplexQuasiIso : MorphismProperty (kFlatComplexes F).FullSubcategory :=
  (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).inverseImage (kFlatComplexes F).ι

variable [(kFlatObjects F).IsClosedUnderIsomorphisms] [HasDerivedCategory B]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

/-- `D(B)` is the localization of the K-flat complexes at the quasi-isomorphisms between
them.  So a bifunctor on K-flat complexes inverting those quasi-isomorphisms descends to
`D(B)`, and a pair of such descents of one bifunctor are isomorphic. -/
instance kFlatComplexQ_isLocalization :
    (kFlatComplexQ F).IsLocalization (kFlatComplexQuasiIso F) :=
  ObjectProperty.ι_comp_Q_isLocalization (kFlatObjects F)

end CochainComplex.KFlatBifunctor
