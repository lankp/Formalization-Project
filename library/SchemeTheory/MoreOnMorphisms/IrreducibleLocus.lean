/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/IrreducibleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ReducedLocus

/-!
# The geometrically irreducible fibre locus, and Stacks 05FT from one generic-fibre statement

Stacks 055B says that for a morphism of finite presentation the level sets of the function counting
the geometrically irreducible components of the fibres are locally constructible. Only the level
set `n = 1` is needed for Stacks 05FT, and only over an affine Noetherian base: the statement that
`Algebra.geometricallyIrreducibleFibreLocus A C` is constructible in `Spec A`.

Both Stacks 055B and Stacks 0579 are proved from the constructibility criterion of Stacks 053Z
together with a statement about the generic fibre over an integral base — here Stacks 055A, that
the number of geometrically irreducible components of the fibres is constant on a nonempty open of
any irreducible closed subset of the base. The criterion and the reduction to an integral base are
carried out, once for any iso-invariant property of the fibres, in
`SchemeTheory.MoreOnMorphisms.ReducedLocus`; this file instantiates that
machinery at irreducibility of the spectrum, and then at being a domain, which is what Stacks
05FT needs.

The upshot is `Algebra.projective_of_geometricallyIntegral_fibres_of_spreadOut`: Stacks 05FT holds
granted the single statement that over a Noetherian domain some nonempty basic open of the base
either lies in or misses the geometrically integral fibre locus. That statement is about the fibres
near the generic point of an integral base — it is EGA IV 9.7.7 read at the generic point, and the
conjunction of the affine cases of Stacks 0577, 0578 and 055A, as
`Algebra.exists_basicOpen_geometricallyIntegral` records. Neither Noetherian approximation nor any
topology on the base is left.

## Implementation notes

The fibre property used in `Algebra.geometricallyIrreducibleFibreLocus` is
`IrreducibleSpace (PrimeSpectrum R)`, and in `Algebra.geometricallyIntegralFibreLocus` it is
`IsDomain R`; the first is invariant under ring isomorphism because a ring isomorphism induces a
homeomorphism of spectra (`PrimeSpectrum.homeomorphOfRingEquiv`), the second because an isomorphism
is injective.

Nothing here carries a `@[stacks 055B]` or `@[stacks 05FT]` attribute: all the statements are
conditional on a generic-fibre dichotomy, and a conditional statement tagged with the tag of an
unconditional one would misreport what is proved. Both dichotomies have since been supplied —
the irreducible one in
`SchemeTheory.MoreOnMorphisms.Flat.GeometricallyIrreducibleFibreLocus` and the reduced one in
`SchemeTheory.MoreOnMorphisms.ReducedFibreFromSmoothLocus` — so Stacks 05FT is
proved there, as `Algebra.projective_of_geometricallyIntegral_fibres`; Stacks 055B remains
untagged because only the affine case of its level set `n = 1` is available in this form.

## References

* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
* [Stacks Project, Tag 055A](https://stacks.math.columbia.edu/tag/055A)
* [Stacks Project, Tag 0555](https://stacks.math.columbia.edu/tag/0555)
* [Stacks Project, Tag 053Z](https://stacks.math.columbia.edu/tag/053Z)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat Topology
open scoped TensorProduct

universe u

namespace Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The geometrically irreducible fibre locus is the fibre locus of the property that the spectrum
is irreducible. -/
theorem geometricallyIrreducibleFibreLocus_eq_fibreLocus (A C : Type u) [CommRing A] [CommRing C]
    [Algebra A C] :
    geometricallyIrreducibleFibreLocus A C =
      fibreLocus A C (fun R _ => IrreducibleSpace (PrimeSpectrum R)) := rfl

/-- Irreducibility of the spectrum is invariant under ring isomorphism, a ring isomorphism
inducing a homeomorphism of spectra. -/
theorem irreducibleSpace_primeSpectrum_congr {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IrreducibleSpace (PrimeSpectrum R) ↔ IrreducibleSpace (PrimeSpectrum S) :=
  (PrimeSpectrum.homeomorphOfRingEquiv e).irreducibleSpace_iff

end Algebra

end
