/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalCotangentTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.MorphismsOfSchemes.DiagonalChartPresentation.Basic

/-!
# The module `I / I²` under an isomorphism of rings

## Main definitions

* `DCAG.DiagonalCotangentTransport.cotangentEquiv`: for a bijective algebra map `A ⟶ B` and an ideal
  `I` of `B` with preimage `J`, the isomorphism `J / J² ≃ I / I²`.

## Main results

* `DCAG.DiagonalCotangentTransport.cotangentEquiv_toCotangent`: it takes the class of `x` to that of
  its image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace DCAG.DiagonalCotangentTransport

section Ring

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- If `A ⟶ B` is bijective and `J` is the preimage of an ideal `I` of `B`, then `J / J² ⟶ I / I²`
is bijective. -/
theorem bijective_mapCotangent (hbij : Function.Bijective (algebraMap A B))
    (J : Ideal A) (I : Ideal B) (hJI : Ideal.comap (algebraMap A B) I = J)
    (h : J ≤ Ideal.comap (algebraMap A B) I) :
    Function.Bijective (Ideal.mapCotangent J I (Algebra.ofId A B) h) := by
  have hker : RingHom.ker (algebraMap A B) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 hbij.1
  have heq : Ideal.comap (algebraMap A B) I = RingHom.ker (algebraMap A B) ⊔ J := by
    rw [hker, bot_sup_eq]
    exact hJI
  refine ⟨?_, Ideal.mapCotangent_surjective_of_comap_eq hbij.2 heq⟩
  rw [← LinearMap.ker_eq_bot, Ideal.mapCotangent_ker_of_surjective hbij.2 heq, hker, bot_inf_eq]
  simp

/-- For a bijective algebra map `A ⟶ B` and an ideal `I` of `B` with preimage `J`, the isomorphism
`J / J² ≃ I / I²`. -/
noncomputable def cotangentEquiv (hbij : Function.Bijective (algebraMap A B))
    (J : Ideal A) (I : Ideal B) (hJI : Ideal.comap (algebraMap A B) I = J)
    (h : J ≤ Ideal.comap (algebraMap A B) I) :
    J.Cotangent ≃ₗ[A] I.Cotangent :=
  LinearEquiv.ofBijective _ (bijective_mapCotangent hbij J I hJI h)

/-- The isomorphism `cotangentEquiv` takes the class of `x` to the class of its image in `B`. -/
theorem cotangentEquiv_toCotangent (hbij : Function.Bijective (algebraMap A B))
    (J : Ideal A) (I : Ideal B) (hJI : Ideal.comap (algebraMap A B) I = J)
    (h : J ≤ Ideal.comap (algebraMap A B) I) (x : A) (hx : x ∈ J)
    (hy : algebraMap A B x ∈ I) :
    cotangentEquiv hbij J I hJI h (J.toCotangent ⟨x, hx⟩) =
      I.toCotangent ⟨algebraMap A B x, hy⟩ :=
  rfl

end Ring

end DCAG.DiagonalCotangentTransport
