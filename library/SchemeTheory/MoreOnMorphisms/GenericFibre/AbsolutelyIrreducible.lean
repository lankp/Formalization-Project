/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/AbsolutelyIrreducible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import SchemeTheory.MoreOnMorphisms.GenericFibre.PolynomialQuotientBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Absolute irreducibility of the equation of a hypersurface

Let `K̄/K` be an extension of fields and let `q ∈ K[x₁, …, xₙ]` generate the kernel of a
homomorphism to a field extension `L` of `K`. If `L ⊗[K] K̄` is a domain, then `q` is irreducible
over `K̄`: the ring `K̄[x₁, …, xₙ] ⧸ (q)` embeds into `L ⊗[K] K̄`, as `K̄` is flat over `K`.

## Main results

* `MvPolynomial.irreducible_map_of_isDomain_tensor`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Definition 10.49.1 (Tag 05DX)](https://stacks.math.columbia.edu/tag/05DX)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace MvPolynomial

/-- Let `K` be a field, let `K̄` be a field extension of `K` and let `L` be a `K`-algebra with `L
⊗[K] K̄` a domain. If a nonzero `q : MvPolynomial ι K` is such that `MvPolynomial ι K ⧸ (q)` embeds
into `L` over `K`, then the coefficientwise image of `q` in `K̄[xᵢ]` is irreducible. -/
@[ega "IV 9.7.4" "a ⇒ b"]
theorem irreducible_map_of_isDomain_tensor {K : Type u} [Field K] {Kbar : Type v} [Field Kbar]
    [Algebra K Kbar] {ι : Type w} {L : Type*} [CommRing L] [Algebra K L]
    (hL : IsDomain (L ⊗[K] Kbar)) {q : MvPolynomial ι K} (hq : q ≠ 0)
    (φ : (MvPolynomial ι K ⧸ Ideal.span {q}) →ₐ[K] L) (hφ : Function.Injective φ) :
    Irreducible (q.map (algebraMap K Kbar)) := by
  have _ := hL
  have hinj : Function.Injective (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := Kbar) φ.toLinearMap hφ
  have hdom : IsDomain ((MvPolynomial ι K ⧸ Ideal.span {q}) ⊗[K] Kbar) :=
    hinj.isDomain (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)).toRingHom
  have hdom2 : IsDomain (MvPolynomial ι Kbar ⧸ Ideal.span {q.map (algebraMap K Kbar)}) :=
    MulEquiv.isDomain _
      (MvPolynomial.quotientSpanTensorEquiv K Kbar ι q).symm.toRingEquiv.toMulEquiv
  have hprime : (Ideal.span {q.map (algebraMap K Kbar)}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom2
  have hqne : q.map (algebraMap K Kbar) ≠ 0 := fun h ↦ hq <|
    MvPolynomial.map_injective _ (algebraMap K Kbar).injective (by simpa using h)
  exact ((Ideal.span_singleton_prime hqne).mp hprime).irreducible

end MvPolynomial
