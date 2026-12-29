/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/ModuleSheafSpectralSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives

/-!
# The Leray spectral sequence of a morphism of ringed spaces, for sheaves of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `K` be an object of `D⁺(Mod(𝒪_X))`.
Taking sections on `X` is taking sections on `Y` of the direct image, with scalars restricted
along the map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)` induced by `f`, and the direct image of an injective
`𝒪_X`-module has acyclic sections over every open of `Y` — [Stacks, Tag 01EX] part (2).  The
Grothendieck spectral sequence of [Stacks, Tag 015N] therefore applies to the composition
`Γ(Y, -) ∘ f_*` and produces a spectral sequence of `Γ(Y, 𝒪_Y)`-modules
```
E_2^{p,q} = H^p(Y, R^q f_* K)
```
which is bounded, converges to `H^*(X, K)` and induces a finite filtration on each
`H^n(X, K)`, the abutment being the hypercohomology of `X` with scalars restricted along `f`.

## Main results

* `abutmentIso`: the abutment of that spectral sequence is the hypercohomology of `X`, with
  scalars restricted along `Γ(Y, 𝒪_Y) ⟶ Γ(f^{-1}(⊤), 𝒪_X)`.

## Implementation notes

* As for [Stacks, Tag 015N] and [Stacks, Tag 0132], a spectral sequence "converging to
  `H^*(K)`" is a spectral sequence together with a filtered complex `K` whose spectral
  sequence it is: its pages are identified with the quotients `Z_r^{p,q}/D_r^{p,q}` of
  [Stacks, Tag 012M], and boundedness, finiteness of the filtration induced on cohomology and
  convergence are properties of that presentation.
* Everything is stated for `RingedSpace.{u, u}` and `SheafOfModules.{u}`, the universe
  constraint imposed by Mathlib's adjunction for the pushforward of presheaves of modules.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015N](https://stacks.math.columbia.edu/tag/015N)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedPushforwardSections

universe u

namespace DCAG.Cohomology.LerayModules

attribute [local instance] HasDerivedCategory.standard

-- The instance getting pointwise right derivability from `EnoughInjectives` is tried before the
-- one that would prove termwise injectivity of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Sections over an open subset of a ringed space form an additive functor. -/
local instance evaluationAdditive (X : RingedSpace.{u, u}) (V : Opens X.carrier) :
    (SheafOfModules.evaluation (structureSheafRing X) (op V)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **The abutment of the Leray spectral sequence is the hypercohomology of `X`.**  The derived
functor of `Γ(Y, -) ∘ f_*` is the derived functor of sections over `f^{-1}(⊤)` followed by the
derived restriction of scalars along `Γ(Y, 𝒪_Y) ⟶ Γ(f^{-1}(⊤), 𝒪_X)`. -/
noncomputable def abutmentIso :
    (modulePushforward f ⋙ SheafOfModules.evaluation (structureSheafRing Y)
        (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus ≅
      (SheafOfModules.evaluation (structureSheafRing X)
          (op ((opensMap f).obj (⊤ : Opens Y.carrier)))).rightDerivedFunctorPlus ⋙
        (ModuleCat.restrictScalars
          ((structureSheafHom f).hom.app
            (op (⊤ : Opens Y.carrier))).hom).rightDerivedFunctorPlus :=
  compIso _ _ (rightAcyclic_modulePushforward_obj f ⊤) ≪≫
    (rightDerivedSectionsRestrictionIso f ⊤).symm

end DCAG.Cohomology.LerayModules

end
