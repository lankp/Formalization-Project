/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/NilpotentCertified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition

/-!
# Stacks 0H75 at the three-field certificate of Stacks 0652

Let `R' → R` be a surjective map of commutative rings whose kernel is a nilpotent ideal, let `K`
be an object of `D(R')` and let `L` be derived extension of scalars along `R' → R`. Then `L.obj K`
has Tor amplitude in `[a, b]` if and only if `K` does. This is Stacks 0H75, and it is proved here
with both Tor amplitudes read off a `DCAG.TorAmplitude.CertifiedDerivedTensoring` — the
bifunctor, its comparison with termwise tensoring, and the `IsLeftDerivedFunctor` certificate,
which is exactly the datum Stacks 0652 reads Tor amplitude off and nothing more.

## Implementation notes

`StacksFrontier.Homology.TorAmplitude.Nilpotent` proves the same equivalence over
`CochainComplex.DerivedTensor.DerivedTensorProductGeneral`, an eight-field datum that carries in
addition the comparison at pairs of K-flat complexes, its naturality, and the commutation with
the shift and the exactness in *each* variable. A richer hypothesis makes a weaker theorem, so
that form does not state Stacks 0H75: the source reads Tor amplitude off the three fields of
Stacks 0652 only. This file removes that gap.

The three fields suffice because they already pin the bifunctor down. For each module `M`, the
functor `- ⊗ᴸ M[0]` is the *total left derived functor* of termwise tensoring by `M`, and a total
left derived functor is unique up to a unique natural isomorphism
(`CategoryTheory.Functor.leftDerivedNatIso`). So any two certificates on one ring compute the same
cohomology modules, and the Tor-amplitude predicate cannot tell them apart. The proof exploits
this twice:

* `derivedTensorScalarLiftIso` transports an arbitrary certificate along the change of coefficient
  ring `scalarLift` of `Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison`, identifying it
  with
  the *canonical* certificate over the lifted ring. `hasTorAmplitude_iff_scalarLift` reads that off
  as an equivalence of Tor-amplitude predicates.
* over the lifted rings the ring universe and the module universe coincide, so the canonical
  derived tensor product of Stacks 0BYI is available there and carries all eight fields. The
  same-universe form `hasTorAmplitudeIn_derivedExtensionScalars_iff_sameUniverse` therefore
  applies to it, and the eight-field theorem is never reproved.

Transporting the derived base change to the lifted rings is `derivedExtensionLiftSquare`, and it
is uniqueness of left derived functors again. On modules, extension of scalars commutes with the
coefficient changes (`extensionLiftSquare`) because both composites are left adjoint to the same
functor, by `restrictionLiftSquare` and `Adjunction.leftAdjointUniq`. On derived categories, `L`
followed by the coefficient change is a total left derived functor because postcomposing with an
equivalence preserves the universal property, and the coefficient change followed by the derived
extension of scalars along the lifted map is one by
`CategoryTheory.LocalizerMorphism.isLeftDerivedFunctor_iff_precomp`; the two termwise functors are
identified by `extensionLiftSquare`, so `Functor.leftDerivedNatIso` identifies the composites. The
derived extension of scalars along the lifted map is not assumed but constructed, by
`CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral`.

## References

* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks Project, Tag 0H75](https://stacks.math.columbia.edu/tag/0H75)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace DCAG.TorAmplitude

universe u v w q₁ q₂

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

/-! ### Moving a ring map into the common module universe -/

/-- Extension of scalars along a map of rings in two independent universes is additive: it is a
left adjoint of restriction of scalars, which is additive. The instance is what lets termwise
extension of scalars be read on cochain complexes at the free module universe of the source
statement. -/
public instance additive_extendScalars_free {R' : Type u} {R : Type v} [CommRing R'] [CommRing R]
    (f : R' →+* R) : (ModuleCat.extendScalars.{u, v, max u v w} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} f).left_adjoint_additive

end

end DCAG.TorAmplitude
