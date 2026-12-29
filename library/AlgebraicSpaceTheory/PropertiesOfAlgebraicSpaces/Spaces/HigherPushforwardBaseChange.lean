/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherPushforwardBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.Topos.AbelianInverseImageExact
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange

/-!
# Étale base change for higher direct images of abelian sheaves

Let

```
X' --i--> X
|f'       |f
Y' --g--> Y
```

be a cartesian square of algebraic spaces over a scheme `S` contained in a big fppf site `B`,
with `g` étale.  Stacks 03LR has two conclusions: part (1), for a sheaf of sets `F` on
`X_étale`, direct image commutes with restriction, `f'_{small,*}(F|_{X'}) = (f_{small,*}F)|_{Y'}`;
and part (2), for `F` an abelian sheaf, the same holds for the higher direct images,
`R^i f'_{small,*}(F|_{X'}) = (R^i f_{small,*}F)|_{Y'}`.  Part (1) is
`AlgebraicGeometry.Space.smallEtalePushforwardBaseChangeIso`.  This file proves part (1) for
abelian sheaves, and part (2) under the hypothesis `h03F3` that restriction along `i` carries
injective abelian sheaves to injective abelian sheaves (the injective-preservation half of
Stacks 03F3).  Part (1) for abelian sheaves is deduced from part (1) for sheaves of sets for any
four morphisms of topoi `a, b, c, d` together with a natural isomorphism
`a⁻¹ ⋙ b_* ≅ c_* ⋙ d⁻¹`, and the base change of higher right derived functors is proved as a
general statement of homological algebra.

## Main definitions

* `DCAG.HigherPushforwardBaseChange.rightDerivedBaseChangeIso` and
  `DCAG.HigherPushforwardBaseChange.rightDerivedPlusBaseChangeIso`: base change for higher right
  derived functors
  across a square of additive functors, in the injective-resolution convention
  `CategoryTheory.Functor.rightDerived` and in the derived-category convention
  `CategoryTheory.Functor.rightDerivedPlus` respectively.

## Implementation notes

These isomorphisms are built from the equality of site functors and are not identified with the
canonical base-change comparison maps; Stacks 03LR part (2) for the canonical comparison is
`AlgebraicGeometry.Space.isIso_smallEtaleAbelianHigherBaseChangeMap`.

Two monoidal structures on `Sheaf J (Type w)` are in scope: the cartesian one, with which
`CategoryTheory.Sites.AbelianSheaf` builds its commutative group objects, and the one inherited
from presheaves by `CategoryTheory.ObjectProperty.fullMonoidalSubcategory`.  Instance search
reaches the latter first, over which `CategoryTheory.Functor.Braided.ofChosenFiniteProducts`
produces no braided structure; the local instance priorities below make search go through the
cartesian structure.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
* [Stacks Project, Tag 03FU](https://stacks.math.columbia.edu/tag/03FU)
* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 0A4K](https://stacks.math.columbia.edu/tag/0A4K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] CategoryTheory.SemiCartesianMonoidalCategory.toMonoidalCategory

attribute [local instance 5000]
  CategoryTheory.CartesianMonoidalCategory.toSemiCartesianMonoidalCategory

attribute [local instance 3000]
  DCAG.Topos.AbelianInverseImage.instCartesianMonoidalCategorySheafType_preliminaries

attribute [local instance 3000]
  DCAG.Topos.AbelianInverseImage.instBraidedCategorySheafType_preliminaries

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.HigherPushforwardBaseChange

/-! ### Base change for higher right derived functors -/

section Derived

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {A' : Type u₂} [Category.{v₂} A'] [Abelian A']
  {D : Type u₃} [Category.{v₃} D] [Abelian D]
  {D' : Type u₄} [Category.{v₄} D'] [Abelian D']

/-- **Base change for higher right derived functors, injective-resolution convention.**  Let

```
A --R--> A'
|F       |F'
D --R'-> D'
```

be a square of additive functors between abelian categories with injective resolutions, with
`R` and `R'` exact and `R` moreover carrying injective objects to injective objects, and let
`α : R ⋙ F' ≅ F ⋙ R'`.  Then `R ⋙ R^n F' ≅ R^n F ⋙ R'` for every `n`, naturally. -/
noncomputable def rightDerivedBaseChangeIso [HasInjectiveResolutions A]
    [HasInjectiveResolutions A'] (R : A ⥤ A') [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] [R.PreservesInjectiveObjects] (F : A ⥤ D) [F.Additive]
    (F' : A' ⥤ D') [F'.Additive] (R' : D ⥤ D') [R'.Additive] [PreservesFiniteLimits R']
    [PreservesFiniteColimits R'] (α : R ⋙ F' ≅ F ⋙ R') (n : ℕ) :
    R ⋙ F'.rightDerived n ≅ F.rightDerived n ⋙ R' :=
  letI : R'.PreservesHomology := Functor.preservesHomologyOfExact R'
  (DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso R F' n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso α n ≪≫ Functor.rightDerivedCompIso F R' n

end Derived

end DCAG.HigherPushforwardBaseChange

end
