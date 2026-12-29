/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/GoodIrreducible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.SpreadOut

/-!
# Spreading out a reducible generic fibre, and the irreducible half of Stacks 05FT

`SchemeTheory.MoreOnMorphisms.SpreadOut` proves the *bad* half of the
generic-fibre dichotomy for the geometrically reduced fibre locus — the affine case of Stacks 0577
at the generic point — and for the geometrically integral one, leaving the two *good* halves (the
affine cases of Stacks 0578 and Stacks 055A) as the only hypotheses of
`Algebra.projective_of_geometricallyIntegral_fibres_of_good_halves`. The bad half for the
geometrically **irreducible** fibre locus was not among them, because the technique used there does
not reach it: a failure of irreducibility of `Spec (T ⊗[D] K)` is a pair of elements with nilpotent
product neither of which is nilpotent, and "not nilpotent" is not an equational condition that a
single coordinate functional of a free module can keep alive in a fibre.

**This file proves that bad half**, by replacing the functional with Chevalley's theorem. For an
element `a` of a finite type algebra `A` over a domain `E`, the set of primes `q` of `E` whose
fibre `κ(q) ⊗[E] A` still has `1 ⊗ₜ a` non-nilpotent is the image in `Spec E` of the basic open
`D(a) ⊆ Spec A`, which is constructible; and it contains the generic point of `Spec E` as soon as
`a` is non-nilpotent in `A` and `A` is free over `E`. So it contains a nonempty basic open of
`Spec E`. Running this for both elements of the pair and intersecting the two basic opens produces
a nonempty basic open of `Spec E` over which every fibre has non-prime nilradical, hence reducible
spectrum.

Two points make the argument work. That the generic point is in the image is elementary and uses
freeness only through `Module.Free.exists_linearMap_apply_ne_zero`: the set
`{e ⬝ aⁿ | e ≠ 0}` is a multiplicative subset of `A` avoiding `0`, so some prime of `A` misses it,
and such a prime misses `a` and contracts to `(0)`. And that a prime `P` of `A` over `q` with
`a ∉ P` keeps `1 ⊗ₜ a` non-nilpotent is
`Algebra.not_isNilpotent_one_tmul_of_comap_eq`: the residue field `κ(P)` is a `κ(q)`-algebra by
`Ideal.ResidueField.map`, so the fibre maps to it, and `a` has nonzero image there.

Note that the two witnesses necessarily come from *different* primes of `A` — their product is
nilpotent, so every prime of `A` contains one of them — which is why the fibre over `q`, and not
the residue field at a single prime of `A`, has to be the ring in which the failure is exhibited.

With this half proved, the good half for the geometrically irreducible fibre locus is equivalent to
constructibility of that locus, exactly as
`StacksFrontier.RingTheory.GeometricallyIntegral.GoodReduced` shows for the reduced one. So both
remaining gaps in Stacks 05FT are now gaps of the same kind, and
`Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible_halves` records Stacks 05FT
as following from the affine cases of Stacks 0579 and Stacks 055B alone.

## Main results

* `Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible_halves`: Stacks 05FT from
  the affine cases of Stacks 0579 and of the level set `n = 1` of Stacks 055B.

## Implementation notes

Constructibility of the image of a basic open is Chevalley's theorem,
`PrimeSpectrum.isConstructible_comap_image`, which needs `E → E ⊗[D] T` to be of finite
presentation; it is, because `E` is Noetherian and the base change of a finite type algebra is of
finite type. That is the only place the Noetherian hypothesis on `E` is used, and it is why the
spreading step asks for it where
`Algebra.exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free` does not.

The degenerate failure — `T ⊗[D] K` the zero ring, whose spectrum is empty and therefore not
irreducible — is carried along as the left alternative of the witness disjunction, exactly as in
the integral case, and is handled by
`Algebra.forall_not_mem_geometricallyIrreducibleFibreLocus_of_subsingleton`. Unlike for
reducedness it cannot be ignored: the zero ring is reduced but its spectrum is not irreducible.

Nothing here carries a `@[stacks 055A]` or `@[stacks 055B]` attribute. Only one half of Stacks 055A
is proved, and the statements about Stacks 055B remain conditional on the other half.

## References

* [Stacks Project, Tag 055A](https://stacks.math.columbia.edu/tag/055A)
* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
-/

@[expose] public section

open PrimeSpectrum Topology

open scoped TensorProduct

universe u

namespace Algebra

/-- **Stacks 05FT from the affine cases of Stacks 0579 and Stacks 055B.** Let `R → S` be flat of
finite presentation and suppose `S ⊗[R] κ(p)` is geometrically integral over `κ(p)` for every prime
`p` of `R`. Then `S` is a projective `R`-module, provided that over every Noetherian ring the
geometrically reduced fibre locus and the geometrically irreducible fibre locus of a finite type
algebra are constructible.

By Stacks 05DY the geometrically integral fibre locus is the intersection of those two, so
`Algebra.isConstructible_geometricallyIntegralFibreLocus` discharges the single hypothesis of
`Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible`. By
`Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus_iff_isConstructible` and
`Algebra.exists_basicOpen_subset_geometricallyIrreducibleFibreLocus_iff_isConstructible` the two
hypotheses are interchangeable with the good halves of Stacks 0578 and Stacks 055A, which is the
form `Algebra.projective_of_geometricallyIntegral_fibres_of_good_halves` takes them in. -/
theorem projective_of_geometricallyIntegral_fibres_of_isConstructible_halves
    (hred : ∀ (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
      [Algebra.FiniteType A C], IsConstructible (geometricallyReducedFibreLocus A C))
    (hirr : ∀ (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
      [Algebra.FiniteType A C], IsConstructible (geometricallyIrreducibleFibreLocus A C))
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
        Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField)) :
    Module.Projective R S :=
  projective_of_geometricallyIntegral_fibres_of_isConstructible
    (fun R₀ S₀ _ _ _ _ _ _ =>
      isConstructible_geometricallyIntegralFibreLocus R₀ S₀ (hirr R₀ S₀) (hred R₀ S₀)) h

end Algebra

end
