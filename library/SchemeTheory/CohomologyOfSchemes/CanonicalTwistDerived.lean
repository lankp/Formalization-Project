/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CanonicalTwistDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import SchemeTheory.CohomologyOfSchemes.CanonicalTwist
public import SchemeTheory.CohomologyOfSchemes.TwistQuasiCoherentDerived
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical twist of `ℙⁿ_R` in the derived category

Let `R` be a commutative ring, `n ≥ 0` and `X = ℙⁿ_R = Proj R[T₀, …, Tₙ]`, and let
`π : X ⟶ Spec R` be the structure morphism. This file reads the two consequences of Serre's
computation collected in
`library/SchemeTheory/CohomologyOfSchemes/CanonicalTwist.lean` — the trace
isomorphism `Hⁿ(X, 𝒪(-n-1)) ≅ R` with the concentration of that cohomology in degree `n`, and the
total acyclicity of `𝒪(-1), …, 𝒪(-n)` — as statements about `RΓ(X, -) : D(𝒪_X) ⥤ D(R)` applied to
the `D_QCoh` objects of `DCAG.ProjectiveSpace.Cohomology.twistQcoh`.

Two of the three statements below are strictly stronger than their input, because they also cover
the degrees `q < 0`, which Serre's computation — indexed by `q : ℕ` — says nothing about. There
the vanishing is left t-exactness of an unbounded right derived functor,
`DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj`: a module placed in cohomological
degree zero is bounded below by zero, hence so is `RΓ` of it. So the acyclicity statement is an
assertion about the *object* `RΓ(X, 𝒪(d))` of `D(R)` and not only about its cohomology modules.

These are the inputs that the Stacks project's computation of the twisted inverse image on
projective space, [Stacks, Tag 0A9W], takes from the cohomology of projective space: there the
trace isomorphism is what produces the map `Rf_*(f^*ℒ(-n-1)[n]) → 𝒪_Y` from which the asserted
isomorphism `c : f^*ℒ(-n-1)[n] → a(𝒪_Y)` is obtained by adjunction, and the acyclicity is what
makes the comparison vacuous on the remaining generators `𝒪_X(-1), …, 𝒪_X(-n)` of
[Stacks, Tag 0A9V].

## Implementation notes

The derived-category model is the locally small one, as in
`library/SchemeTheory/CohomologyOfSchemes/TwistQuasiCoherentDerived.lean`; see
the implementation notes there for why, and for why no isomorphism is transported between models.

`DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj` is stated for
`DCAG.DerivedFunctor.totalRightDerived`, which is the same functor as
`AlgebraicGeometry.derivedGlobalSectionsOver`: both are the total right derived functor of the
degreewise functor on the homotopy category of cochain complexes, and both spellings are
`abbrev`s of that. The bound `0` it is applied at comes from the instance
`DCAG.ProjectiveSpace.Cohomology.isGE_twistQcoh_obj`, which has to be stated because
`DCAG.ProjectiveSpace.Cohomology.twistQcoh` is a `def`: instance search will not unfold it to
see the single complex underneath.

No `@[stacks]` attribute is attached. Each statement is one value or one range of the twist in
Serre's computation, whose covering set is registered on the declarations named in the
implementation notes of
`library/SchemeTheory/CohomologyOfSchemes/CanonicalTwist.lean`, moved to the
model of the derived category in which the duality machinery is written. Nothing here is a new
reading of a source result.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.ProjectiveCohomology (polyGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-- **A sheaf of modules placed in cohomological degree zero has no cohomology below degree
zero.** This is Mathlib's instance for the single functors of the canonical t-structure, named so
that it can be applied at a *concrete* scheme: at `X = Proj R[T₀, …, Tₙ]` instance search does not
find it, and the application of this lemma does. -/
theorem isGE_singleFunctor_obj (X : Scheme.{u}) (M : X.Modules) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0 :=
  inferInstance

end DCAG.ProjectiveSpace.Cohomology

end
