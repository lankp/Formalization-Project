/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded

/-!
# The affine local model of the conormal algebra

Let `i : Z ⟶ X` be a closed immersion of affine schemes, say `Spec S ⟶ Spec R` with
`R ⟶ S` surjective with kernel `I`.  The conormal algebra of `i` is the graded
`S`-algebra `⨁ₙ Iⁿ/Iⁿ⁺¹`, and its degree-`n` piece is the pullback of the quasi-coherent
sheaf `Iⁿ` along `i`.  This file proves the ring-theoretic content of that statement:
the base change of `Iⁿ` along `R ⟶ R/I` is `Iⁿ/Iⁿ⁺¹`, canonically, and the resulting
identification is multiplicative and unital for the multiplication of the associated graded
ring of `I`.

Everything here is stated for an arbitrary ideal `I` of a commutative ring `R`, with a second
set of statements for a surjective algebra map, which is the form in which a chart of a closed
immersion presents its ideal (as `RingHom.ker` of the map on sections).

## Implementation notes

`AssociatedGraded.power I n` is `I ^ n • ⊤` as a submodule of `R`, which is `I ^ n` but not
syntactically so;  `powEquivPower` is the (identity on carriers) linear equivalence between the
two spellings, and it is what lets the `AssociatedGraded` multiplication be used on quotients
of `↥(I ^ n)`.  The degree-`n` piece is formed inside the subtype `↥(I ^ n)` with denominator
the *preimage* of `I ^ (n + 1)`, as in `AssociatedGraded.piece`, so no choice of
representatives is needed anywhere.

The base-change identification is Mathlib's `TensorProduct.quotTensorEquivQuotSMul` together
with `DCAG.Conormal.smul_top_eq_comap`, which says that the submodule `I • ⊤` of `↥(I ^ n)`
is the preimage of `I ^ (n + 1)`.  That is the only place where `pow_succ'` — i.e.
`I ^ (n + 1) = I * I ^ n` rather than `I ^ n * I` — is used, and it is what makes the
identification `R`-linear on the nose rather than only up to the commutativity isomorphism.

The surjective-algebra-map versions are deduced from the `R ⧸ I` versions along
`DCAG.Conormal.quotKerLinearEquiv`, so they assert the same mathematics;  they are stated
separately because a closed immersion of affine schemes presents its ideal as a `RingHom.ker`
and not as an abstract ideal with a quotient.  That identification is built by hand from
`Submodule.liftQ` rather than taken from `Ideal.quotientKerAlgEquivOfSurjective`:  the latter
is indexed by an `AlgHom`, so using it for `Algebra.ofId R S` puts
`RingHom.ker (Algebra.ofId R S)` into the statement, which is only definitionally — not
syntactically — the `RingHom.ker (algebraMap R S)` that the rest of the file and every caller
uses, and the resulting quotient types then carry two different `HasQuotient` instances.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Section 15.4](https://stacks.math.columbia.edu/tag/07VD)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Conormal

variable {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)

section Surjective

variable {R' S : Type*} [CommRing R'] [CommRing S] [Algebra R' S]

/-- A surjective algebra map identifies `S` with `R ⧸ RingHom.ker (algebraMap R S)`,
`R`-linearly. -/
noncomputable def quotKerLinearEquiv (hS : Function.Surjective (algebraMap R' S)) :
    (R' ⧸ RingHom.ker (algebraMap R' S)) ≃ₗ[R'] S := by
  refine LinearEquiv.ofBijective
    ((RingHom.ker (algebraMap R' S)).liftQ (Algebra.linearMap R' S) le_rfl) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  · intro s
    obtain ⟨r, hr⟩ := hS s
    exact ⟨Submodule.Quotient.mk r, hr⟩

/-- `quotKerLinearEquiv` sends the class of `r` to `algebraMap R' S r`. -/
@[simp]
theorem quotKerLinearEquiv_mk (hS : Function.Surjective (algebraMap R' S)) (r : R') :
    quotKerLinearEquiv hS (Ideal.Quotient.mk (RingHom.ker (algebraMap R' S)) r) =
      algebraMap R' S r := rfl

end Surjective

end DCAG.Conormal

end
