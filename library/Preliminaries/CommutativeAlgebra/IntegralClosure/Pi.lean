/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegralClosure/Pi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral elements of a finite product of rings

## Main results

* `isIntegral_pi_iff`: `s : ∏ S i` is integral over `∏ R i` if and only if each `s i` is integral
  over `R i`.
* `isIntegral_pi_iff_const`: the same over a fixed ring.
* `IsIdempotentElem.isIntegral`: idempotents are integral.

## References

* [Stacks Project, Tag 0CY8](https://stacks.math.columbia.edu/tag/0CY8)
-/

@[expose] public section

/-- The structure map of a product of algebras acts componentwise. -/
theorem algebraMap_pi_apply (ι : Type*) (R : ι → Type*) (S : ι → Type*)
    [∀ i, CommSemiring (R i)] [∀ i, Semiring (S i)] [∀ i, Algebra (R i) (S i)]
    (r : ∀ i, R i) (i : ι) :
    (algebraMap (∀ i, R i) (∀ i, S i) r) i = algebraMap (R i) (S i) (r i) :=
  rfl

/-- An element of a finite product of `R`-algebras is integral over `R` if and only if its
components are. -/
theorem isIntegral_pi_iff_const
    {R ι : Type*} [CommRing R] [Finite ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] (x : ∀ i, S i) :
    IsIntegral R x ↔ ∀ i, IsIntegral R (x i) := by
  refine ⟨fun h i ↦ h.map (Pi.evalAlgHom R S i), fun h ↦ ?_⟩
  let := Fintype.ofFinite ι
  choose p hp hz using h
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hp i), funext fun i ↦ ?_⟩
  change (Pi.evalAlgHom R S i) (Polynomial.aeval x (∏ j, p j)) = 0
  rw [← Polynomial.aeval_algHom_apply]
  simp only [Pi.evalAlgHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

/-- Let `R i → S i` be a finite family of ring maps. An element `s` of `∏ S i` is integral over
`∏ R i` if and only if each `s i` is integral over `R i`. -/
@[stacks 0CY8]
theorem isIntegral_pi_iff (ι : Type*) [Finite ι] (R : ι → Type*) (S : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
    (s : ∀ i, S i) :
    IsIntegral (∀ i, R i) s ↔ ∀ i, IsIntegral (R i) (s i) := by
  refine ⟨fun hs i ↦ hs.map_of_comp_eq (Pi.evalRingHom R i) (Pi.evalRingHom S i) rfl, fun h ↦ ?_⟩
  let (i : ι) : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
  let (i : ι) : Algebra (∀ j, R j) (S i) :=
    ((algebraMap (R i) (S i)).comp (Pi.evalRingHom R i)).toAlgebra
  have (i : ι) : IsScalarTower (∀ j, R j) (R i) (S i) := .of_algebraMap_eq fun _ ↦ rfl
  have (i : ι) : Algebra.IsIntegral (∀ j, R j) (R i) :=
    ⟨RingHom.isIntegral_of_surjective _ (Function.surjective_eval i)⟩
  exact (isIntegral_pi_iff_const s).mpr fun i ↦ isIntegral_trans (s i) (h i)

/-- An idempotent is integral over every base ring. -/
theorem IsIdempotentElem.isIntegral {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {e : A}
    (he : IsIdempotentElem e) : IsIntegral R e :=
  ⟨Polynomial.X ^ 2 - Polynomial.X,
    Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by norm_num)),
    by simp [sq, he.eq]⟩
