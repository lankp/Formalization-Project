/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/FaithfullyFlatEffectiveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.EffectiveDescent
public import SchemeTheory.Descent.Modules.FaithfullyFlatEffective
public import SchemeTheory.Descent.UniversallyInjective.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithfully flat descent for modules is effective

Let `R → A` be a faithfully flat ring map. Then every descent datum for modules along `R → A`
is effective, and extension of scalars is an equivalence from `R`-modules onto the category of
descent data. This is Stacks 023N.

The mathematics is already present: descent of modules is effective exactly for the
universally injective ring maps, which is
`ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective` (Stacks 08XA), and a
faithfully flat ring map is universally injective, which is
`Algebra.UniversallyInjective.of_faithfullyFlat` of
`library/SchemeTheory/Descent/Modules/FaithfullyFlatEffective.lean`; that file also
assembles the two into part (2) of Stacks 023N,
`ModuleCat.isEffectiveDescentMorphismForModules_of_faithfullyFlat`. What this file adds are the
further forms of Stacks 023N that consumers ask for.

## Main results

* `ModuleCat.DescentData.invariantsBaseChangeEquiv` is the counit of part (3) of Stacks 023N at
  a single descent datum: its base extension of the invariants is the datum itself.

## Implementation notes

Part (1) of Stacks 023N is extracted from part (2) rather than proved separately. The
underlying module of `ModuleCat.canonicalDatum R A M` is `A ⊗[R] M` and its transition
isomorphism sends `(a ⊗ m) ⊗ b` to `a ⊗ (b ⊗ m)` definitionally, so an isomorphism of descent
data from the canonical datum of `M` to `D` has exactly the shape that
`ModuleCat.DescentData.IsEffective` asks for: the underlying `A`-linear isomorphism is the
required `(A ⊗[R] M) ≃ₗ[A] D.module`, and the compatibility is the `comm` field of that
isomorphism evaluated at `(a ⊗ m) ⊗ b`.

`ModuleCat.DescentData.invariantsBaseChangeEquiv` is the counit of part (3) at a single descent
datum, which is all most consumers need.  The identification of the inverse *functor* with
`(N, φ) ↦ H⁰(s(N_•))`, which is what part (3) asserts, is
`DCAG.Descent.faithfullyFlatInvariantsEquivalence_inverse` of
`StacksFrontier/AlgebraicGeometry/Descent/Modules/InvariantsInverseFunctor.lean`.

## References

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 08XA](https://stacks.math.columbia.edu/tag/08XA)
* [Stacks Project, Tag 05CK](https://stacks.math.columbia.edu/tag/05CK)
-/

@[expose] public section

universe u w

open CategoryTheory TensorProduct

namespace ModuleCat

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]

/-- The counit of part (3) of Stacks 023N at a single descent datum: for a faithfully flat ring
map `R → A` and every descent datum `D` the base extension of
`ModuleCat.invariantSubmodule R A D` is `D` itself, by the `A`-linear isomorphism sending
`a ⊗ m` to `a • m`. -/
@[sga "1 VIII 1.6"]
public noncomputable def DescentData.invariantsBaseChangeEquiv
    (D : DescentData.{u, u, max u w} R A) :
    (A ⊗[R] invariantSubmodule R A D) ≃ₗ[A] D.module :=
  descentCounitLinearEquiv R A (Algebra.UniversallyInjective.of_faithfullyFlat R A) D

/-- The isomorphism of Stacks 023N, part (3), sends `a ⊗ m` to `a • m`. -/
@[simp]
public theorem DescentData.invariantsBaseChangeEquiv_tmul
    (D : DescentData.{u, u, max u w} R A) (a : A) (m : invariantSubmodule R A D) :
    DescentData.invariantsBaseChangeEquiv R A D (a ⊗ₜ[R] m) = a • (m.1 : D.module) :=
  descentCounitLinearEquiv_tmul R A _ D a m

end ModuleCat

end
