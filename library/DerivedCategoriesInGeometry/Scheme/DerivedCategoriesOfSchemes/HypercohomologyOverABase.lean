/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/HypercohomologyOverABase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOverABase
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor

/-!
# Hypercohomology of a scheme over a base ring, read through restriction of scalars

Let `X` be a scheme over a commutative ring `A`, with structure morphism
`f : X ⟶ Spec A`. Two derived global-sections functors on `D(𝒪_X)` are in play, and the
geometry produces results about both:

* the one carried by a `DCAG.Cohomology.FilteredComplex.CanonicalTruncationSpectralSequence`,
  `T.RΓ : D(𝒪_X) ⥤ D(Γ(X, 𝒪_X))`, which is what the hypercohomology spectral sequence of
  [Stacks, Tag 0BKK] abuts to, and which is linear only over the ring of global functions;
* `AlgebraicGeometry.derivedGlobalSectionsOver f : D(𝒪_X) ⥤ D(A)`, the `A`-linear one, which is
  what statements over the base ring — [Stacks, Tag 0G9P], [Stacks, Tag 0G9Z] — are phrased with.

Restriction of scalars along `A ≅ Γ(Spec A, 𝒪) ⟶ Γ(X, 𝒪_X)` is exact, so composing `T.RΓ` with
the functor it induces on derived categories gives a right derived functor of `A`-linear global
sections; uniqueness of right derived functors identifies it with
`derivedGlobalSectionsOver f`, and exactness again lets the identification be read on homology.
The outcome is `AlgebraicGeometry.baseHypercohomologyIso`: the hypercohomology module of the
truncation datum, regarded as an `A`-module, is the cohomology of `A`-linear derived global
sections.

This is the same assembly as `AlgebraicGeometry.groupDerivedSections` and
`AlgebraicGeometry.groupHypercohomologyIso`, which carry it out for the forgetful functor to
abelian groups instead of for restriction of scalars.

## Main definitions

* `AlgebraicGeometry.baseSections`: `A`-linear global sections of `𝒪_X`-modules.

## Implementation notes

`AlgebraicGeometry.globalSectionsOver`, the `A`-linear global sections of
`Preliminaries.DerivedCategories.DerivedGlobalSections`, is phrased with `X.Modules`, the scheme
API's alias for `SheafOfModules X.ringCatSheaf`, whereas the truncation datum is phrased with
`SheafOfModules (structureSheafRing X.toRingedSpace)`. The two are definitionally equal but carry
separately declared instances, and instance search does not cross between them: a goal mixing the
two spellings — `DerivedCategory.Qh.IsLocalization` with `Qh` taken at one and the
quasi-isomorphisms at the other — has no solution even though it is true. Two consequences shape
this file.

First, `globalSectionsOver` is declared under binders
`[HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]`, which mention
`X` and `A` and are therefore included in its signature even though its body does not use them.
So `globalSectionsOver f` carries two universe metavariables and two pending instance goals, and
`(globalSectionsOver f).Additive` is *not* synthesizable while those are open — which is exactly
what `Functor.mapHomotopyCategoryCompIso` asks for when the comparison below is assembled, even
though `example : (globalSectionsOver f).Additive := inferInstance` succeeds on its own. Hence
`baseSections`, which is the same functor written in the truncation datum's spelling and with no
derived category in its signature.

Second, the identification with `derivedGlobalSectionsOver f` is obtained by comparing
`baseDerivedSections` with the *total* right derived functor of `homotopyBaseSections f`, which
is a comparison of two functors in one spelling, so every instance it needs is synthesizable;
`derivedGlobalSectionsOver f` is then reached by a single type ascription, which is a
definitional unfolding and not an instance search.

## References

* [Stacks Project, Tag 0G9P](https://stacks.math.columbia.edu/tag/0G9P)
* [Stacks Project, Tag 0BKK](https://stacks.math.columbia.edu/tag/0BKK)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.FilteredComplex

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- **`A`-linear global sections of a scheme over `A`**, in the spelling of the canonical
truncation datum: sections over `⊤` of a sheaf of `𝒪_X`-modules, regarded as an `A`-module by
restriction of scalars along `A ≅ Γ(Spec A, 𝒪) ⟶ Γ(X, 𝒪_X)`. It is
`AlgebraicGeometry.globalSectionsOver f` by `rfl`. -/
abbrev baseSections : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) ⥤
    ModuleCat.{u} A :=
  SheafOfModules.evaluation (structureSheafRing X.toRingedSpace) (op (⊤ : Opens X.carrier)) ⋙
    restrictScalarsOver f

/-- `A`-linear global sections read on the homotopy category of cochain complexes of
`𝒪_X`-modules, with values in `D(A)`: the functor both comparisons below are units of. -/
abbrev homotopyBaseSections :
    HomotopyCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (baseSections f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

end AlgebraicGeometry

end
