/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SheafHomPushforwardAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedModulePushforwardLeftTExact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardSheafHomHomotopyColimit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackAmplitude

/-!
# An amplitude bound for `R𝓗om`, and `Lg^*` of a derived colimit, on algebraic spaces

The proof of [Stacks, Tag 0DKY] compares the terms of the inverse system
`n ↦ R𝓗om(Kₙ, E)` through the cones `Cₙ` of the transition maps of a system `(Kₙ)` of
approximations of a pseudo-coherent object: each `Cₙ` lies in `D^{≤ -n-1}` and `E` lies in
`D^{≥ a}`, so `R𝓗om(Cₙ, E)` lies in `D^{≥ a + n + 1}`. This file proves the bound behind that
step on an arbitrary algebraic space, and that the derived pullback along any morphism of
algebraic spaces carries derived colimits to derived colimits, which is how the source's
formula is carried to an arbitrary base change.

## Main results

* `AlgebraicGeometry.Space.isGE_smallEtaleDerivedSheafHom`: if `K ∈ D^{≤ d}(𝒪_X)` and
  `E ∈ D^{≥ b}(𝒪_X)` then `R𝓗om(K, E) ∈ D^{≥ b - d}(𝒪_X)`.
* `AlgebraicGeometry.Space.hasCoproducts_derivedCategory_ringedToposStructureRingSheaf`: countable
  direct sums in `D(𝒪_X)` in the spelling over the small étale ringed topos.

## Implementation notes

`Lg^*` is triangulated (`AlgebraicGeometry.Space.isTriangulated_smallEtaleDerivedModulePullback`)
and a left adjoint (`AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction`), so it preserves
direct sums, and `CategoryTheory.Pretriangulated.IsHomotopyColimit.map` applies. That lemma is
stated over the structure sheaf of the small étale ringed topos, the spelling of `Lg^*`.

The bound is `AlgebraicGeometry.RingedSite.isGE_derivedSheafHom` on the equi-universe model of
the small étale site, transported along the exact equivalence of module categories
`AlgebraicGeometry.Space.modulesEquivModelModules`, which preserves cohomology sheaves in both
directions.

## References

* [Stacks Project, Tag 0DKY](https://stacks.math.columbia.edu/tag/0DKY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] abelian_ringedToposStructureRingSheafModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `D(𝒪_X)`, in the spelling over the structure sheaf of the small étale ringed topos at which
`Lf^*` and `R𝓗om` are stated, has countable direct sums ([Stacks, Tag 07D9]). -/
instance hasCoproducts_derivedCategory_ringedToposStructureRingSheaf
    (X : AlgebraicSpaces B S hS) :
    HasCoproducts.{0}
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  hasCoproducts_derivedModules B S hS X

variable {X Y : AlgebraicSpaces B S hS}

/-- **The derived internal Hom of a bounded-above object into a bounded-below object is bounded
below** on an algebraic space: if `K ∈ D^{≤ d}(𝒪_X)` and `E ∈ D^{≥ b}(𝒪_X)`, then
`R𝓗om(K, E) ∈ D^{≥ b - d}(𝒪_X)`. -/
theorem isGE_smallEtaleDerivedSheafHom (K E : derivedModules B S hS X) (d b : ℤ)
    (hK : K.IsLE d) (hE : E.IsGE b) :
    (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj E).IsGE (b - d) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O))
  have : (modulesEquivModelModules B S hS X.1 X.2).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have := hK
  have hK' := DCAG.Homology.isLE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).functor K d
  have hE' := DCAG.Cohomology.DerivedInternalHomPullback.isGE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).functor E b hE
  exact DCAG.Cohomology.DerivedInternalHomPullback.isGE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).inverse _ (b - d)
    (RingedSite.isGE_derivedSheafHom (smallEtaleModelRingedSite B S hS X.1 X.2) _ _ d b hK' hE')

end AlgebraicGeometry.Space

end
