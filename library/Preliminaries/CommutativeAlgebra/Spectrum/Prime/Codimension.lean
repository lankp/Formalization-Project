/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/Codimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension

/-!
# Codimension in affine schemes of finite type over a field

## Main results

* `PrimeSpectrum.topologicalKrullDimAt_comap_add_height_eq`: for a surjection
  `S' → S` of algebras of finite type over a field and a point `x` of `X = Spec S` with image `x'`
  in `X' = Spec S'`, `dim_{x'} X' - dim_x X = ht(x') - ht(x)`.

## References

* [Stacks Project, Tag 00P2](https://stacks.math.columbia.edu/tag/00P2)
-/

@[expose] public section

universe u v w

namespace DCAG.Spectrum.RelativeCodimension

open PrimeSpectrum

/-- If `f : A →ₐ[R] B` is surjective on stalks and `q = p.comap f` for a prime `p ⊆ B`, then the
residue fields at `q` and at `p` have the same transcendence degree over `R`, as elements of
`ℕ∞`: the canonical map `κ(q) → κ(p)` is then bijective, hence an `R`-algebra isomorphism. -/
private lemma toENat_trdeg_residueField_eq_of_surjectiveOnStalks {R : Type*} [CommRing R]
    {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : f.toRingHom.SurjectiveOnStalks) (q : Ideal A) [q.IsPrime]
    (p : Ideal B) [p.IsPrime] (hq : q = p.comap f.toRingHom) :
    Cardinal.toENat (Algebra.trdeg R q.ResidueField) =
      Cardinal.toENat (Algebra.trdeg R p.ResidueField) := by
  have e : q.ResidueField ≃ₐ[R] p.ResidueField :=
    AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ q p f hq) (hf.residueFieldMap_bijective q p hq)
  simpa using congrArg Cardinal.toENat e.lift_trdeg_eq

end DCAG.Spectrum.RelativeCodimension

namespace PrimeSpectrum

/-- Let `f : S' → S` be a surjection of algebras of finite type over a field, and let `x' ∈ Spec S'`
be the image of `x ∈ Spec S`. Then `dim_{x'} Spec S' - dim_x Spec S = ht(x') - ht(x)`. -/
@[stacks 00P2]
theorem topologicalKrullDimAt_comap_add_height_eq
    (k : Type u) [Field k] {S' : Type v} {S : Type w} [CommRing S'] [CommRing S]
    [Algebra k S'] [Algebra k S] [Algebra.FiniteType k S'] (f : S' →ₐ[k] S)
    (hf : Function.Surjective f) (x : PrimeSpectrum S) :
    topologicalKrullDimAt (PrimeSpectrum S') (comap f.toRingHom x) +
        (x.asIdeal.height : WithBot ℕ∞) =
      topologicalKrullDimAt (PrimeSpectrum S) x +
        ((comap f.toRingHom x).asIdeal.height : WithBot ℕ∞) := by
  have : Algebra.FiniteType k S := .of_surjective f hf
  have key : Cardinal.toENat (Algebra.trdeg k (comap f.toRingHom x).asIdeal.ResidueField) =
      Cardinal.toENat (Algebra.trdeg k x.asIdeal.ResidueField) :=
    DCAG.Spectrum.RelativeCodimension.toENat_trdeg_residueField_eq_of_surjectiveOnStalks f
      (RingHom.surjectiveOnStalks_of_surjective hf) _ _ (PrimeSpectrum.comap_asIdeal f.toRingHom x)
  rw [topologicalKrullDimAt_eq_height_add_trdeg_residueField k (comap f.toRingHom x),
    topologicalKrullDimAt_eq_height_add_trdeg_residueField k x, key]
  push_cast
  abel

end PrimeSpectrum
