/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PushforwardSheafHomHomotopyColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.DerivedCategories.DerivedCategory.AdjunctionUnitTruncations
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomCoproducts
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit

/-!
# Direct image of the derived internal Hom out of a homotopy colimit

Let `f : X ⟶ Y` be a morphism of algebraic spaces, let `K = hocolim Kₙ` in `D(𝒪_X)` and let
`E` be an object of `D(𝒪_X)`. The proof of [Stacks, Tag 0DKY] computes

`Rf_* R𝓗om(K, E) = R lim Rf_* R𝓗om(Kₙ, E)`

and, for `L = hocolim Lₙ` in `D(𝒪_Y)`, `R𝓗om(L, 𝒪_Y) = R lim R𝓗om(Lₙ, 𝒪_Y)`. So as soon as the
two inverse systems `n ↦ Rf_* R𝓗om(Kₙ, E)` and `n ↦ R𝓗om(Lₙ, 𝒪_Y)` are isomorphic, the objects
`Rf_* R𝓗om(K, E)` and `R𝓗om(L, 𝒪_Y)` are isomorphic. This file proves these three facts.

## Implementation notes

`R𝓗om` on an algebraic space is `AlgebraicGeometry.Space.smallEtaleDerivedSheafHom`, the derived
internal Hom of the equi-universe model of the small étale ringed site read through the derived
equivalence `AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence`. The first result is
therefore `AlgebraicGeometry.RingedSite.isDerivedLimit_derivedSheafHom_of_isHomotopyColimit'` on
the model, transported along the two halves of that equivalence: the functor carries derived
colimits to derived colimits (`CategoryTheory.Pretriangulated.IsHomotopyColimit.map`) and the
inverse, being a right adjoint, carries derived limits to derived limits
(`DCAG.Injectives.isDerivedLimit_map_rightAdjoint`).

## References

* [Stacks Project, Tag 0A07](https://stacks.math.columbia.edu/tag/0A07)
* [Stacks Project, Tag 0A0A](https://stacks.math.columbia.edu/tag/0A0A)
* [Stacks Project, Tag 0DKY](https://stacks.math.columbia.edu/tag/0DKY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `D(𝒪_X)` has countable products: it is the derived category of a Grothendieck abelian
category ([Stacks, Tag 07D9]). -/
instance hasProducts_derivedModules (X : AlgebraicSpaces B S hS) :
    HasProducts.{0} (derivedModules B S hS X) :=
  letI := HasDerivedCategory.standard (Modules.{u, u} B S hS X.1 X.2)
  haveI : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X.1 X.2) :=
    isGrothendieckAbelian_ringedToposStructureRingSheaf B S hS X
  haveI : HasProducts.{u} (derivedModules B S hS X) :=
    (DCAG.Injectives.hasProducts_derivedCategory _ : HasProducts.{u} _)
  hasProducts_shrink.{0, u}

/-- `D(𝒪_X)` has countable direct sums: it is the derived category of a Grothendieck abelian
category ([Stacks, Tag 07D9]). -/
instance hasCoproducts_derivedModules (X : AlgebraicSpaces B S hS) :
    HasCoproducts.{0} (derivedModules B S hS X) :=
  letI := HasDerivedCategory.standard (Modules.{u, u} B S hS X.1 X.2)
  haveI : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X.1 X.2) :=
    isGrothendieckAbelian_ringedToposStructureRingSheaf B S hS X
  haveI : HasCoproducts.{u} (derivedModules B S hS X) :=
    (DCAG.Injectives.hasCoproducts_derivedCategory _ : HasCoproducts.{u} _)
  hasCoproducts_shrink.{0, u}

end AlgebraicGeometry.Space

end
