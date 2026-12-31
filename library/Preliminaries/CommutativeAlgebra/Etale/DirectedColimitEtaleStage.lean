/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/DirectedColimitEtaleStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.SquareStandardEtalePresentation

/-!
# Étale covers over a directed colimit of rings

## Main results

* `MvPolynomial.exists_ge_etale_surjective_quotient_of_directed`: let `A` be the colimit of a
  directed system `(G i)` of rings. An étale `A`-algebra `D` with `Spec D → Spec A` surjective is
  the base change of an étale algebra over some `G j` that is surjective on spectra.

## References

* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 00U9](https://stacks.math.columbia.edu/tag/00U9)
* [Stacks Project, Tag 07RR](https://stacks.math.columbia.edu/tag/07RR)
-/

@[expose] public section

universe u v w w'

open MvPolynomial TensorProduct

namespace MvPolynomial

variable {ι : Type u} [Preorder ι] {G : ι → Type v} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {A : Type w} [CommRing A] {φ : ∀ i, G i →+* A}

private theorem exists_ge_surjective_comap_quotient [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h] (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) =
    φ i x) (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0) (D : Type w')
    [CommRing D] [Algebra A D]
    (hD : Function.Surjective (PrimeSpectrum.comap (algebraMap A D))) (i₀ : ι) (n : ℕ)
    (g : Fin n → MvPolynomial (Fin n) A)
    (e : D ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)) (j₀ : ι) (hi₀ : i₀ ≤ j₀)
    (hmap : ∀ {j j' : ι} (h : j ≤ j') (q : Fin n → MvPolynomial (Fin n) (G j)),
    (∀ k, map (φ j) (q k) = g k) → ∀ k, map (φ j') (map (f j j' h) (q k)) = g k) (j₁ : ι)
    (h₀₁ : j₀ ≤ j₁) (q₁ : Fin n → MvPolynomial (Fin n) (G j₁))
    [hetale₁ : Algebra.Etale (G j₁) (MvPolynomial (Fin n) (G j₁) ⧸ Ideal.span (Set.range q₁))]
    (hq₁ : ∀ k, map (φ j₁) (q₁ k) = g k)
    (hker : ∀ a ∈ Ideal.span (Set.range q₁),
    ((Ideal.Quotient.mk (Ideal.span (Set.range g))).comp (MvPolynomial.map (φ j₁))) a = 0) :
    ∃ (n : ℕ) (j : ι) (_ : i₀ ≤ j) (q : Fin n → MvPolynomial (Fin n) (G j)),
      Algebra.Etale (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)) ∧
      Function.Surjective (PrimeSpectrum.comap
      (algebraMap (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)))) ∧
      Nonempty (D ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range fun k ↦ map (φ j) (q k))) :=
      by
  classical
  set L : (MvPolynomial (Fin n) (G j₁) ⧸ Ideal.span (Set.range q₁)) →+*
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)) :=
    Ideal.Quotient.lift _ _ hker with hLdef
  set θ : (MvPolynomial (Fin n) (G j₁) ⧸ Ideal.span (Set.range q₁)) →+* D :=
    (e.symm : _ →ₐ[A] D).toRingHom.comp L with hθdef
  have hcomm : (algebraMap A D).comp (φ j₁) = θ.comp
      (algebraMap (G j₁) (MvPolynomial (Fin n) (G j₁) ⧸ Ideal.span (Set.range q₁))) := by
    ext x
    change algebraMap A D (φ j₁ x)
      = e.symm (Ideal.Quotient.mk (Ideal.span (Set.range g)) (MvPolynomial.map (φ j₁) (C x)))
    rw [MvPolynomial.map_C]
    exact (e.symm.commutes (φ j₁ x)).symm
  -- Step (4): surjectivity on spectra at a yet later stage.
  obtain ⟨j₂, h₁₂, hsurj₂⟩ :=
    exists_ge_surjective_comap_quotient_of_directed hφ hsurj hzero q₁ (algebraMap A D) θ hcomm hD
  set q₂ : Fin n → MvPolynomial (Fin n) (G j₂) := fun k ↦ map (f j₁ j₂ h₁₂) (q₁ k) with hq₂def
  refine ⟨n, j₂, hi₀.trans (h₀₁.trans h₁₂), q₂, ?_, hsurj₂, ?_⟩
  · -- Étaleness is carried from `j₁` to `j₂`: the family there presents the base change.
    let := (f j₁ j₂ h₁₂).toAlgebra
    have := hetale₁
    obtain ⟨ebc⟩ := nonempty_quotientSpanEquiv_tensor_of_le (f := f) h₁₂ q₁
    exact Algebra.Etale.of_equiv ebc
  · -- The presentation at `j₂` still reads as the presentation of `D` over `A`.
    exact ⟨e.trans (Ideal.quotientEquivAlgOfEq A
      (congrArg (Ideal.span ∘ Set.range) (funext (hmap h₁₂ q₁ hq₁)))).symm⟩

private theorem exists_ge_etale_surjective_quotient_of_map_eq [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h] (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) =
    φ i x) (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0) (D : Type w')
    [CommRing D] [Algebra A D] [Algebra.Etale A D]
    (hD : Function.Surjective (PrimeSpectrum.comap (algebraMap A D))) (i₀ : ι) [Nonempty ι] (n : ℕ)
    (g : Fin n → MvPolynomial (Fin n) A)
    (hgunit : IsUnit ((Ideal.Quotient.mk (Ideal.span (Set.range g))) (detJacobian g)))
    (e : D ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range g)) :
    ∃ (n : ℕ) (j : ι) (_ : i₀ ≤ j) (q : Fin n → MvPolynomial (Fin n) (G j)),
      Algebra.Etale (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)) ∧
      Function.Surjective (PrimeSpectrum.comap
      (algebraMap (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)))) ∧
      Nonempty (D ≃ₐ[A] MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range fun k ↦ map (φ j) (q k))) :=
      by
  classical
  obtain ⟨j₀, hi₀, q₀, hq₀⟩ :=
    exists_ge_forall_map_eq_square_of_directed (f := f) hφ hsurj g i₀
  -- Mapping a lifted family further up the system and then to `A` still gives `g`.
  have hmap : ∀ {j j' : ι} (h : j ≤ j') (q : Fin n → MvPolynomial (Fin n) (G j)),
      (∀ k, map (φ j) (q k) = g k) → ∀ k, map (φ j') (map (f j j' h) (q k)) = g k :=
    fun h q hq k ↦ by rw [map_map_eq_of_comp hφ, hq]
  -- Step (3): the Jacobian determinant is still invertible at a later stage, so the
  -- presentation there is étale.
  obtain ⟨j₁, h₀₁, hetale₁⟩ :=
    exists_ge_etale_quotient_of_directed hφ hsurj hzero q₀ (by rwa [funext hq₀])
  set q₁ : Fin n → MvPolynomial (Fin n) (G j₁) := fun k ↦ map (f j₀ j₁ h₀₁) (q₀ k) with hq₁def
  have hq₁ : ∀ k, map (φ j₁) (q₁ k) = g k := hmap h₀₁ q₀ hq₀
  -- The map out of the stage's presentation into `D`, and the square it makes commute.
  have himg : Ideal.map
      (MvPolynomial.map (φ j₁) : MvPolynomial (Fin n) (G j₁) →+* MvPolynomial (Fin n) A)
      (Ideal.span (Set.range q₁)) = Ideal.span (Set.range g) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (Ideal.span ∘ Set.range) (funext hq₁)
  have hker : ∀ a ∈ Ideal.span (Set.range q₁),
      ((Ideal.Quotient.mk (Ideal.span (Set.range g))).comp
        (MvPolynomial.map (φ j₁))) a = 0 := by
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← himg]
    exact Ideal.mem_map_of_mem _ ha
  exact exists_ge_surjective_comap_quotient hφ hsurj hzero D hD i₀ n g e
    j₀ hi₀ hmap j₁ h₀₁ q₁ hq₁ hker

/-- Let `A` be the colimit of a directed system `(G i)` of rings, in the form of the hypotheses
`hφ`, `hsurj` and `hzero`, and `D` an étale `A`-algebra with `Spec D → Spec A` surjective. Then
beyond every index there are an index `j` and `n` polynomials `q` in `n` variables over `G j` such
that `G j[x] ⧸ (q)` is étale over `G j` and surjective on spectra, and `D ≃ A[x] ⧸ (q)` over `A`. -/
theorem exists_ge_etale_surjective_quotient_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    (D : Type w') [CommRing D] [Algebra A D] [Algebra.Etale A D]
    (hD : Function.Surjective (PrimeSpectrum.comap (algebraMap A D))) (i₀ : ι) :
    ∃ (n : ℕ) (j : ι) (_ : i₀ ≤ j) (q : Fin n → MvPolynomial (Fin n) (G j)),
      Algebra.Etale (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)) ∧
        Function.Surjective (PrimeSpectrum.comap
          (algebraMap (G j) (MvPolynomial (Fin n) (G j) ⧸ Ideal.span (Set.range q)))) ∧
        Nonempty (D ≃ₐ[A] MvPolynomial (Fin n) A ⧸
          Ideal.span (Set.range fun k ↦ map (φ j) (q k))) := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨n, g, hgunit, ⟨e⟩⟩ :=
    Algebra.exists_square_presentation_isUnit_detJacobian_of_etale A D
  -- Lift the relations to a stage.
  exact exists_ge_etale_surjective_quotient_of_map_eq hφ hsurj hzero D hD i₀ n g
    hgunit e

end MvPolynomial
