/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/Codimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension

/-!
# Codimension in affine schemes of finite type over a field

## Main results

* `PrimeSpectrum.localKrullDim_comap_add_height_eq_localKrullDim_add_height_comap`: for a surjection
  `S' → S` of algebras of finite type over a field and a point `x` of `X = Spec S` with image `x'`
  in `X' = Spec S'`, `dim_{x'} X' - dim_x X = ht(x') - ht(x)`.

## References

* [Stacks Project, Tag 00P2](https://stacks.math.columbia.edu/tag/00P2)
-/

@[expose] public section

universe u v w

@[expose] public section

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

end

@[expose] public section

namespace PrimeSpectrum

/-- **Stacks 00P2.** Let `k` be a field, let `f : S' → S` be a surjection of finite type
`k`-algebras, let `x ∈ Spec S` be a point and let `x' = comap f x` be the corresponding point of
`Spec S'`. Then the dimension of `Spec S'` at `x'` exceeds the dimension of `Spec S` at `x` by
exactly the amount by which the height of `x'` exceeds the height of `x`. -/
@[stacks 00P2 "`dim_x X` is `TopologicalSpace.localKrullDim`, Definition 0055 (4), and
`height 𝔭` is `Ideal.height`, as in the sibling 00P1; the source's difference of differences is
stated as the equivalent equality of sums, subtraction in `WithBot ℕ∞` being truncated."]
public theorem localKrullDim_comap_add_height_eq_localKrullDim_add_height_comap
    (k : Type u) [Field k] {S' : Type v} {S : Type w} [CommRing S'] [CommRing S]
    [Algebra k S'] [Algebra k S] [Algebra.FiniteType k S'] (f : S' →ₐ[k] S)
    (hf : Function.Surjective f) (x : PrimeSpectrum S) :
    TopologicalSpace.localKrullDim (PrimeSpectrum S') (comap f.toRingHom x) +
        (x.asIdeal.height : WithBot ℕ∞) =
      TopologicalSpace.localKrullDim (PrimeSpectrum S) x +
        ((comap f.toRingHom x).asIdeal.height : WithBot ℕ∞) := by
  have : Algebra.FiniteType k S := .of_surjective f hf
  have key : Cardinal.toENat (Algebra.trdeg k (comap f.toRingHom x).asIdeal.ResidueField) =
      Cardinal.toENat (Algebra.trdeg k x.asIdeal.ResidueField) :=
    DCAG.Spectrum.RelativeCodimension.toENat_trdeg_residueField_eq_of_surjectiveOnStalks f
      (RingHom.surjectiveOnStalks_of_surjective hf) _ _ (PrimeSpectrum.comap_asIdeal f.toRingHom x)
  rw [localKrullDim_eq_height_add_trdeg_residueField k (comap f.toRingHom x),
    localKrullDim_eq_height_add_trdeg_residueField k x, key]
  push_cast
  abel

end PrimeSpectrum

end
