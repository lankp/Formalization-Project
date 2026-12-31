/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/DirectedColimitPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.DirectedColimit
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Étale presentations over a directed colimit of rings

Let `A` be the colimit of a directed system `(G i)` of rings.

## Main definitions

* `Algebra.tensorQuotientSpanEquiv`: the isomorphism `T ⊗[R] (R[x] ⧸ (g)) ≃ T[x] ⧸ (g)`.

## Main results

* `Algebra.etale_mvPolynomialQuotient_of_isUnit_det`: `n` polynomials in `n` variables whose
  Jacobian determinant is invertible in the quotient present an étale algebra.
* `MvPolynomial.exists_ge_isUnit_detJacobian_of_directed`,
  `MvPolynomial.exists_ge_etale_quotient_of_directed`: if the Jacobian determinant is invertible
  over `A`, then it is invertible over some `G j`, and the presentation over `G j` is étale.
* `MvPolynomial.exists_ge_surjective_comap_quotient_of_directed`: if the algebra over `A` is
  surjective on spectra, then so is its model over some `G j`.

## References

* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 00U9](https://stacks.math.columbia.edu/tag/00U9)
-/

@[expose] public section

universe u v w

open MvPolynomial TensorProduct

/-! ### The Jacobian determinant of a square family of polynomials -/

namespace MvPolynomial

/-- The Jacobian determinant of a family of polynomials indexed by the variables: the determinant
of the matrix of partial derivatives `∂g_b/∂x_a`. -/
noncomputable def detJacobian {R : Type u} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : κ → MvPolynomial κ R) : MvPolynomial κ R :=
  (Matrix.of fun a b ↦ pderiv a (g b)).det

/-- The Jacobian determinant commutes with base change: forming the matrix of partial derivatives
of the image family and taking its determinant is the same as taking the image of the Jacobian
determinant. -/
theorem map_detJacobian {R : Type u} [CommRing R] {S : Type v} [CommRing S] (ψ : R →+* S)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → MvPolynomial κ R) :
    map ψ (detJacobian g) = detJacobian fun k ↦ map ψ (g k) := by
  rw [detJacobian, detJacobian, RingHom.map_det]
  congr 1
  ext a b
  simp [pderiv_map]

end MvPolynomial

/-! ### The standard-étale criterion -/

namespace Algebra

/-- A family of polynomials over `R`, indexed by the finitely many variables, whose Jacobian
determinant is invertible in `R[x] ⧸ (g)` presents an étale `R`-algebra. -/
@[sga "1 I 7.4" "(F)"]
theorem etale_mvPolynomialQuotient_of_isUnit_det {R : Type u} [CommRing R] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (g : κ → MvPolynomial κ R)
    (hg : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detJacobian g))) :
    Algebra.Etale R (MvPolynomial κ R ⧸ Ideal.span (Set.range g)) := by
  have hmat : (PreSubmersivePresentation.naive (v := g) (R := R) _root_.id
      Function.injective_id).jacobiMatrix = Matrix.of fun a b ↦ pderiv a (g b) := by
    ext a b
    simp [PreSubmersivePresentation.jacobiMatrix_naive]
  have hjac : (PreSubmersivePresentation.naive (v := g) (R := R) _root_.id
      Function.injective_id).jacobian
      = Ideal.Quotient.mk (Ideal.span (Set.range g)) (detJacobian g) := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact congrArg (fun M ↦ algebraMap _ _ (Matrix.det M)) hmat
  have : IsStandardSmoothOfRelativeDimension 0 R (MvPolynomial κ R ⧸ Ideal.span (Set.range g)) :=
    SubmersivePresentation.isStandardSmoothOfRelativeDimension
      { __ := PreSubmersivePresentation.naive (v := g) _root_.id Function.injective_id
        jacobian_isUnit := hjac ▸ hg } (by simp [Presentation.dimension])
  infer_instance

end Algebra

/-! ### Descending the presentation to a stage -/

namespace MvPolynomial

variable {ι : Type u} [Preorder ι] {G : ι → Type v} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {A : Type w} [CommRing A] {φ : ∀ i, G i →+* A}

/-- Let `g` be a family of polynomials over `G i`, indexed by the variables. If its Jacobian
determinant is invertible in `A[x] ⧸ (g)`, then it is invertible in `G j[x] ⧸ (g)` for some
`j ≥ i`. -/
theorem exists_ge_isUnit_detJacobian_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {i : ι} (g : κ → MvPolynomial κ (G i))
    (hg : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range fun k ↦ map (φ i) (g k)))
      (detJacobian fun k ↦ map (φ i) (g k)))) :
    ∃ (j : ι) (h : i ≤ j), IsUnit (Ideal.Quotient.mk
      (Ideal.span (Set.range fun k ↦ map (f i j h) (g k)))
      (detJacobian fun k ↦ map (f i j h) (g k))) := by
  rw [← map_detJacobian] at hg
  obtain ⟨j, hij, hj⟩ :=
    exists_ge_isUnit_quotientMk_of_directed hφ hsurj hzero g (detJacobian g) hg
  exact ⟨j, hij, by rwa [map_detJacobian] at hj⟩

/-- Let `g` be a family of polynomials over `G i`, indexed by the variables. If its Jacobian
determinant is invertible in `A[x] ⧸ (g)`, then `G j[x] ⧸ (g)` is étale over `G j` for some
`j ≥ i`. -/
theorem exists_ge_etale_quotient_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {i : ι} (g : κ → MvPolynomial κ (G i))
    (hg : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range fun k ↦ map (φ i) (g k)))
      (detJacobian fun k ↦ map (φ i) (g k)))) :
    ∃ (j : ι) (h : i ≤ j), Algebra.Etale (G j)
      (MvPolynomial κ (G j) ⧸ Ideal.span (Set.range fun k ↦ map (f i j h) (g k))) := by
  obtain ⟨j, hij, hj⟩ :=
    exists_ge_isUnit_detJacobian_of_directed hφ hsurj hzero g hg
  exact ⟨j, hij, Algebra.etale_mvPolynomialQuotient_of_isUnit_det _ hj⟩

/-- Finitely many polynomials over the colimit `A` are the images of polynomials over some `G j`,
where `j` may be taken above any given index. -/
theorem exists_ge_forall_map_eq_square_of_directed [IsDirectedOrder ι] [Nonempty ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    {κ : Type*} [Finite κ] (g : κ → MvPolynomial κ A) (i₀ : ι) :
    ∃ (j : ι) (_ : i₀ ≤ j) (q : κ → MvPolynomial κ (G j)), ∀ k, map (φ j) (q k) = g k :=
  exists_ge_forall_map_eq_of_directed hφ hsurj g i₀

end MvPolynomial

/-! ### Base change of a finitely presented quotient of a polynomial ring -/

namespace Algebra

/-- The base change to `T` of `R[x] ⧸ (v)` is `T[x] ⧸ (v)`. -/
noncomputable def tensorQuotientSpanEquiv (R : Type u) [CommRing R] (T : Type v) [CommRing T]
    [Algebra R T] {ιp : Type*} {σ : Type*} (v : ιp → MvPolynomial σ R) :
    T ⊗[R] (MvPolynomial σ R ⧸ Ideal.span (Set.range v))
      ≃ₐ[T] MvPolynomial σ T ⧸
        Ideal.span (Set.range fun k ↦ MvPolynomial.map (algebraMap R T) (v k)) :=
  (AlgEquiv.restrictScalars T
      ((Presentation.naive (v := v)).baseChange T).quotientEquiv).symm.trans
    (Ideal.quotientEquivAlgOfEq T
      ((Presentation.naive (v := v)).baseChange T).span_range_relation_eq_ker.symm)

end Algebra

namespace MvPolynomial

variable {ι : Type u} [Preorder ι] {G : ι → Type v} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {A : Type w} [CommRing A] {φ : ∀ i, G i →+* A}

/-- For `i ≤ j` in a directed system of rings and a family `g` of polynomials over `G i`, the
quotient `G j[x] ⧸ (g)` is the base change of `G i[x] ⧸ (g)` along the transition map
`G i → G j`. -/
theorem nonempty_quotientSpanEquiv_tensor_of_le {κ : Type*} {σ : Type*} {i j : ι} (h : i ≤ j)
    (g : κ → MvPolynomial σ (G i)) :
    letI := (f i j h).toAlgebra
    Nonempty ((G j) ⊗[G i] (MvPolynomial σ (G i) ⧸ Ideal.span (Set.range g))
      ≃ₐ[G j] MvPolynomial σ (G j) ⧸ Ideal.span (Set.range fun k ↦ map (f i j h) (g k))) :=
  letI := (f i j h).toAlgebra
  ⟨Algebra.tensorQuotientSpanEquiv (G i) (G j) g⟩

/-- Let `g` be a finite family of polynomials over `G i`, and let `D` be an `A`-algebra with a
compatible map `G i[x] ⧸ (g) → D`. If `Spec D → Spec A` is surjective, then
`Spec (G j[x] ⧸ (g)) → Spec (G j)` is surjective for some `j ≥ i`. -/
theorem exists_ge_surjective_comap_quotient_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {κ : Type*} [Finite κ] {i : ι} (g : κ → MvPolynomial κ (G i))
    {D : Type*} [CommRing D] (χ : A →+* D)
    (θ : (MvPolynomial κ (G i) ⧸ Ideal.span (Set.range g)) →+* D)
    (hcomm : χ.comp (φ i) =
      θ.comp (algebraMap (G i) (MvPolynomial κ (G i) ⧸ Ideal.span (Set.range g))))
    (hD : Function.Surjective (PrimeSpectrum.comap χ)) :
    ∃ (j : ι) (h : i ≤ j), Function.Surjective (PrimeSpectrum.comap
      (algebraMap (G j) (MvPolynomial κ (G j) ⧸
        Ideal.span (Set.range fun k ↦ map (f i j h) (g k))))) := by
  have hfp : (algebraMap (G i)
      (MvPolynomial κ (G i) ⧸ Ideal.span (Set.range g))).FinitePresentation := by
    rw [RingHom.finitePresentation_algebraMap]
    exact (Algebra.Presentation.naive (v := g)).finitePresentation_of_isFinite
  obtain ⟨j, hij, hs⟩ := PrimeSpectrum.exists_ge_surjective_comap_tensorProduct_of_directed
    hφ hsurj hzero hfp χ θ hcomm hD
  obtain ⟨e⟩ := nonempty_quotientSpanEquiv_tensor_of_le hij g
  exact ⟨j, hij, PrimeSpectrum.surjective_comap_algebraMap_of_algEquiv e hs⟩

end MvPolynomial
