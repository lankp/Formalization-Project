/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CodimensionOneDivisor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Codimension-one closed subschemes of projective space: reduction to associated primes

Tag 0BXL asserts that a closed subscheme `Z` of projective space over a Noetherian unique
factorization domain `R`, having no embedded points and with every irreducible component of
codimension one, has a principal homogeneous ideal.

This file proves the algebraic half of that assertion and reduces the tag to a single
ring-theoretic input, stated as the hypothesis `hassoc` of the last theorem.

## Main results

* `codimension_closureSingleton_eq_coheight`: on a scheme, the codimension of the closure of a
  point is the coheight of that point in the specialization order.

## Route

The algebraic engine is already available as
`DCAG.RingTheory.PrincipalCodimOne.isPrincipal_of_forall_associatedPrimes_height_eq_one`:
in a Noetherian unique factorization domain, an ideal all of whose associated primes have
height one is principal. Two steps are added. First, the hypothesis is split into the two
halves the geometry supplies: "every associated prime is minimal over the ideal" is the
absence of embedded points, and "every minimal prime has height one" is the codimension-one
condition on the components. Second, the three ring hypotheses are checked to transfer from
`R` to `MvPolynomial (Fin (n + 1)) R`, through `MvPolynomial.uniqueFactorizationMonoid`,
`MvPolynomial.isNoetherianRing` and the `IsDomain` instance for `MvPolynomial`; the point of
stating this separately is that the transfer is what makes the engine applicable to a
projective coordinate ring at all.

The notion of associated prime used throughout is `Submodule.associatedPrimes I`, the primes
of the form `(I : x).radical` for `x` in the ring, which is the set of associated primes of
the quotient by `I` and hence the algebraic counterpart of the associated points of `Z`.

Separately, the topological hypothesis of the tag is converted into a condition on local
rings. Mathlib compares the coheight of a *point* of a scheme with the Krull dimension of its
local ring (`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`, tag 02IZ) but says nothing
about the codimension of an irreducible closed *subset*; the order isomorphism
`irreducibleSetEquivPoints`, available because a scheme is sober and `T0`, identifies the two
and so transfers the comparison to `codimension`.

## What is not done

The geometric half of tag 0BXL is not proved here, and the hypothesis `hassoc` of the final
theorem is exactly what is missing: that the statement's two geometric hypotheses imply that every
associated prime of the homogeneous ideal of `Z` has height one. Its two geometric hypotheses
are therefore not consumed by that proof, and appear there with underscored names.

Of the three comparisons needed to derive `hassoc`, the third is supplied above — the
codimension of the closure of a point is the Krull dimension of its local ring. The other two
are absent from both Mathlib and this repository. They are the correspondence between closed
subschemes of `Proj S` and saturated homogeneous ideals of `S`, whose own prerequisite is a
graded ring structure on a quotient by a homogeneous ideal, so that `Proj (S ⧸ I)` can be
written at all; and the identification of the associated points of a scheme with the
associated primes of its rings of functions, for which nothing relates
`DCAG.AlgebraicGeometry.AssociatedPointsMono.IsAssociatedPoint` to any ring-level notion of
associated prime.

Tags 0BXK and 05AK are themselves not formalized elsewhere in this repository. The definitions
`idealOfClosedSubscheme`, `IsEmbeddedPoint` and `HasNoEmbeddedPoints` below are transcriptions
of those two tags, assembled from existing material only, recorded here so that the statement of
tag 0BXL can be written down and machine-checked; they should be replaced by general
definitions once those exist. Nothing below weakens or strengthens them.

Also not done is the refinement that the generator may be taken homogeneous, which is the form
in which tag 0BXL is usually read ("cut out by one equation"). The algebraic engine yields a
generator with no control on its degrees, and the additivity of lowest and highest degree in a
graded domain, which is what upgrades it, is not available here.

## References

* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 05AK](https://stacks.math.columbia.edu/tag/05AK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.AssociatedPointsMono
open DCAG.AlgebraicGeometry.ProjTwistSections

universe u w

namespace DCAG.AlgebraicGeometry.CodimensionOneDivisor

-- The grading of a polynomial ring by homogeneous degree is a definition in Mathlib rather
-- than an instance, so it is supplied here exactly as tag 0BXL's own statement supplies it.
attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Translating the codimension hypothesis

The codimension hypothesis of tag 0BXL is topological. These three results convert it into a
statement about the local rings of projective space, which is the form the algebraic engine can
eventually consume. -/

/-- On a scheme, the codimension of the closure of a point is the coheight of that point in the
specialization order.

Mathlib has this comparison only for points (`Order.coheight`), not for irreducible closed
subsets; the order isomorphism `irreducibleSetEquivPoints` between the two, available because a
scheme is sober and `T0`, is what identifies them. -/
theorem codimension_closureSingleton_eq_coheight {X : Scheme.{u}} (x : X) :
    codimension (IrreducibleCloseds.closureSingleton x) = Order.coheight x := by
  have h : IrreducibleCloseds.closureSingleton x = irreducibleSetEquivPoints.symm x :=
    IrreducibleCloseds.ext (by
      rw [IrreducibleCloseds.coe_closureSingleton, coe_irreducibleEquivPoints_symm_apply])
  rw [codimension_eq_coheight, h]
  exact Order.coheight_orderIso irreducibleSetEquivPoints.symm x

/-! ### Transcribed vocabulary

The three definitions in this section are the definitions of tags 0BXK and 05AK, neither of
which is formalized elsewhere in this repository. They are written here out of existing material so
that the statement of tag 0BXL can be written down, and are to be replaced by general versions. -/

end DCAG.AlgebraicGeometry.CodimensionOneDivisor

end
