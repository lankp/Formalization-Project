/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleDerivedConservativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSmallModelPullbackExact

/-!
# `ε^*` is conservative on the derived category of `𝒪_S`-modules

Let `S` be a scheme and let `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)` be the morphism of ringed sites
of Stacks 08H7/070R.  Its inverse image on modules is the associated-module functor
`ε^* = (𝓕 ↦ 𝓕^a)` of Stacks 03DU (4) at `τ = étale`, which this development spells
`AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf`.  Being additive and exact, `ε^*`
induces `ε^*_D : D(𝒪_S) ⥤ D(S_étale, 𝒪)` through Mathlib's
`CategoryTheory.Functor.mapDerivedCategory`.

This file records that `ε^*_D` is *conservative* in the three senses a descent argument needs:
it commutes with taking cohomology sheaves, and the two properties of a cohomology sheaf that a
descent has to pull back along `ε` — vanishing and finite type — descend along it.

The point of all three is that they hold for an **arbitrary** object of `D(𝒪_S)`, with no
quasi-coherence hypothesis.  On `D_QCoh(𝒪_S)` the functor `ε^*_D` is an equivalence
(`AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence`, Stacks 071Q) and
conservativity is a triviality; off the quasi-coherent locus `ε^*` is not faithful, so the
faithful-functor route is unavailable and the input is instead the zero-detection assertion of
Stacks 08H8 for an arbitrary `𝒪_S`-module,
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule_general`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleDerivedHomologyIso`: the comparison
  `Hⁿ(ε^*_D E) ≅ ε^*(Hⁿ E)`, natural in `E : D(𝒪_S)`.

## Main results

* `AlgebraicGeometry.SmallEtale.reflectsMonomorphisms_associatedModule`: `ε^*` reflects
  monomorphisms, the left-exact companion of
  `AlgebraicGeometry.SmallEtale.reflectsEpimorphisms_associatedModule`.

## Implementation notes

The `HasDerivedCategory` instances are left free, as in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Descent/AssociatedModule/SmallEtaleDerivedEquivalence.lean`:
pinning `CategoryTheory.HasDerivedCategory.standard` would put the morphisms of `D(𝒪_S)` one
universe above its objects and make the statements unusable for the quasi-coherent development.
The two sides are allowed to carry different morphism universes, since
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` allows it.

`ε^*` is spelled `AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf` throughout rather than
`AlgebraicGeometry.SmallEtale.associatedModule`.  The two are the same term — the former is an
`abbrev` for the latter — but the source is retyped from
`AlgebraicGeometry.Scheme.Modules` to `SheafOfModules.{u} S.ringCatSheaf`.  Those two types are
equal by `rfl`, yet carry separately declared `CategoryTheory.Category` and
`CategoryTheory.Abelian` instances, and instance search does not cross between them; the
`OfSheaf` spelling is the one at which exactness and additivity of `ε^*` are available as
instances, so it is the one at which `mapDerivedCategory` can be formed.  The same mismatch is
why `reflectsMonomorphisms_associatedModule` and `reflectsIsomorphisms_associatedModule` below
are restated at the `OfSheaf` spelling by a `have`, which is a definitional check rather than a
synthesis and therefore does cross, as for `AlgebraicGeometry.RingedSite.ringSheaf` versus
`AlgebraicGeometry.SmallEtale.structureSheaf`.

`isZero_of_isZero_associatedModule_general` is stated for a module over
`DCAG.Sheaves.RingedToposModules.structureRingSheaf S.zariskiRingedTopos`, a third spelling of
the same sheaf of rings; it too is `rfl`-equal to `S.ringCatSheaf`, and unifies without help.

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
* [Stacks Project, Tag 08WK](https://stacks.math.columbia.edu/tag/08WK)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `ε^*` reflects monomorphisms and isomorphisms of `𝒪_S`-modules -/

/-- **`ε^*` reflects monomorphisms.**  It is left exact — that is Stacks 08H8, formalized as
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModuleOfSheaf` — and it detects
zero objects, by the zero-detection assertion of Stacks 08H8 for an *arbitrary* `𝒪_S`-module,
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule_general`.

This is the left-exact companion of
`AlgebraicGeometry.SmallEtale.reflectsEpimorphisms_associatedModule`, and is stated at the
`OfSheaf` retyping of `ε^*` because that is the spelling at which left exactness is an
instance. -/
theorem reflectsMonomorphisms_associatedModule :
    (associatedModuleOfSheaf B S hS).ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects
    (associatedModuleOfSheaf B S hS) fun F ↦ isZero_of_isZero_associatedModule_general B S hS F

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-! ### `Hⁿ` commutes with `ε^*` on derived categories -/

/-- **`Hⁿ` commutes with `ε^*` on derived categories.**  For every `n : ℤ` there is an
isomorphism `Hⁿ(ε^*_D E) ≅ ε^*(Hⁿ E)`, natural in `E : D(𝒪_S)`.

This is `CategoryTheory.Functor.mapDerivedCategoryHomologyIso` — an exact additive functor
commutes with the homology of the derived category — instantiated at `ε^*`.  Its three
hypotheses are instances at the `OfSheaf` spelling:
`AlgebraicGeometry.SmallEtale.additive_associatedModuleOfSheaf`,
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModuleOfSheaf` (Stacks 08H8) and
`AlgebraicGeometry.SmallEtale.preservesFiniteColimits_associatedModuleOfSheaf`. -/
def associatedModuleDerivedHomologyIso (n : ℤ) :
    (associatedModuleOfSheaf B S hS).mapDerivedCategory ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheaf B S hS)) n ≅
      DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) n ⋙
        associatedModuleOfSheaf B S hS :=
  (associatedModuleOfSheaf B S hS).mapDerivedCategoryHomologyIso n

end Derived

end AlgebraicGeometry.SmallEtale

end
