/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/StalkTests.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import SchemeTheory.Divisors.Meromorphic.RegularIdealSheaves
public import SchemeTheory.Divisors.QuasiRegular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalkwise tests for regularity of a sequence, at the constructed sheaves

`library/Preliminaries/ModulesOnSites/Sheaf/KoszulStalk.lean` and
`library/Preliminaries/ModulesOnSites/Sheaf/KoszulStalkComplexIso.lean` prove the stalk
computations of Stacks Tag 063C for an arbitrary *presentation* of the sheaves involved: the
quotient `O_X/(f₀, …, f_{i-1})` with multiplication by `fᵢ` on it, the quasi-regularity morphism
`(O_X/J)[T₁, …, T_r] ⟶ ⨁_d J^d/J^{d+1}`, and the Koszul complex of `(f₀, …, f_{r-1})` each enter
as data satisfying a characterization, not as a chosen construction.

This file applies those computations to the sheaves that are actually constructed elsewhere in
the library, so that the stalk statements hold of named terms rather than of hypotheses:

* the quotient-with-multiplication datum of Stacks Tag 0639,
  `AlgebraicGeometry.regularSequenceMultiplication`;
* the quasi-regularity datum of Stacks Tag 063B,
  `DCAG.AlgebraicGeometry.QuasiRegular.quasiRegularMap`;
* the tensor/exterior/symmetric algebra package of a sheaf of modules,
  `SheafOfModules.algebras`, which discharges the algebra-bundle hypothesis of the Koszul
  comparison.

## Implementation notes

Two definitions are duplicated across the trees this file joins, in each case *verbatim*, so
the bridges below are `rfl` and are recorded here as the evidence that the duplication is
harmless and removable:

* `DCAG.AlgebraicGeometry.QuasiRegular.germSequence` and
  `DCAG.RegularSequence.germSequence`;
* `DCAG.RingTheory.QuasiRegular.associatedGradedMap` and
  `DCAG.RegularSequence.polynomialQuasiRegularCanonicalMap`.

The sectionwise membership condition is no longer among them: both trees now use the single
`AlgebraicGeometry.IsLocallyInPrecedingIdeal` of
`library/Preliminaries/SheavesOnSpaces/RingedSpace/PrecedingIdealSections.lean`.

The Koszul comparison keeps one hypothesis, and it is not removable here: the chain data of
Stacks Tag 062K. Tag 062K *asserts* the existence and uniqueness of the Koszul differential on
the exterior algebra of `(O_X)ʳ`, and that existence theorem is not proved anywhere in the
library, so there is no term of type `DCAG.RegularSequence.KoszulChainData` to supply. The
algebra bundle, by contrast, *is* constructed — `SheafOfModules.algebras` — and the corollary
below records that, so the Koszul statement's remaining hypothesis is exactly Tag 062K's own
obligation.

The universes of `SheafOfModules.algebras` and of `KoszulChainData` must be written out. In a
binder whose earlier entries fix the site only through the bundle argument, the structure's
universe metavariables are solved as `0` before the bundle is examined; this is the elaboration
pitfall already recorded in
`library/Preliminaries/ModulesOnSites/Sheaf/KoszulSheafDifferential.lean`.

## References

* [Stacks Project, Tag 0639](https://stacks.math.columbia.edu/tag/0639)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063B](https://stacks.math.columbia.edu/tag/063B)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.RegularSequence

/-! ### The Koszul complex, with the algebra bundle discharged -/

section Koszul

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}

/-- **The algebra-bundle hypothesis of the Koszul comparison is satisfied.** The
tensor/exterior/symmetric algebra package of the finite free sheaf `(O♯)ʳ` is the constructed
one, `SheafOfModules.algebras`, so the hypothesis `A` of
`library/Preliminaries/ModulesOnSites/Sheaf/KoszulStalkComplexIso.lean` is not an assumption
about an object that might not exist. -/
noncomputable def koszulAlgebras (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u})
    (r : ℕ) :
    SheafOfModules.TensorExteriorSymmetricAlgebras.{u, u, u} (Opens.grothendieckTopology ↥X)
      (koszulFreeSheaf Osharp r) :=
  SheafOfModules.algebras.{u, u, u} _ _

end Koszul

end DCAG.RegularSequence

end
