/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedPullbackAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatTorIndependent
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Mathlib.RingTheory.Finiteness.Quotient
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackAmplitude
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.KoszulLiftSheaf

/-!
# The amplitude of derived pullback along a Tor-independent base change

Consider a cartesian square

```
X' --g'--> X
|f'        |f
v          v
Spec R' --> Spec R
```

with `X` and `Spec R'` Tor independent over `Spec R`, and suppose `R'` has Tor amplitude in
`[a, b]` over `R`. Then `L(g')^*` lowers lower bounds on cohomology by at most `-a`. At a point
`x'` of `X'` the stalk of `L(g')^*N` is `𝒪_{X',x'} ⊗^𝐋_{𝒪_{X,g'(x')}} N_{g'(x')}`, and the
local ring `𝒪_{X',x'}` has Tor amplitude in `[a, b]` over `𝒪_{X,g'(x')}`: this is
Stacks 0C0V applied to the transposed square and to `𝒪_{Spec R'}`, whose Tor amplitude over
`Spec R` is that of `R'` over `R` (Stacks 0DHY).

## References

* [Stacks Project, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks Project, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks Project, Tag 0AA7](https://stacks.math.columbia.edu/tag/0AA7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.DerivedPullbackAmplitude

attribute [local instance 10000] HasDerivedCategory.standard

section Stalks

open DCAG.ModuleSkyscraper

/-- The stalk of `𝒪_Z`, regarded as a module over itself, at a point `z` is the local ring
`𝒪_{Z,z}` regarded as a module over itself. -/
def modulesStalkUnitIso (Z : Scheme.{u}) (z : Z) :
    (modulesStalkFunctor Z z).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z) :=
  (DCAG.Ample.unitStalkEquiv Z z).toModuleIso

end Stalks

end AlgebraicGeometry.DerivedPullbackAmplitude

end
