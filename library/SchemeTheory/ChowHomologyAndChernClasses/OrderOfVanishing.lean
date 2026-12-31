/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/DenominatorQuotients/ComponentOrder.lean
StacksFrontier/AlgebraicGeometry/Chow/PointClosureFractionFieldOrder.lean
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/Basic.lean
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/SpecOrder.lean
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPullback.lean
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/Degree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle

/-!
# Orders of vanishing

The first two results compare orders of vanishing in isomorphic rings. The others compute the order
of vanishing of a rational function on an integral locally Noetherian scheme.

## Main results

* `Ring.ord_ringEquiv`: an isomorphism of rings preserves the order of vanishing.
* `Ring.ordFrac_ringEquiv`: an isomorphism of one-dimensional Noetherian domains and a compatible
  isomorphism of their fraction fields preserve the order of vanishing.
* `AlgebraicGeometry.Scheme.ord_one`: the order of vanishing of the constant rational function `1`
  is zero at every point.
* `AlgebraicGeometry.Scheme.ord_inv`: the order of vanishing of an inverse is the negative of the
  order of vanishing.
* `AlgebraicGeometry.Scheme.ord_pow`: the order of vanishing of the `m`-th power of a nonzero
  rational function is `m` times its order of vanishing.
* `AlgebraicGeometry.Scheme.finite_support_ord`: on a compact scheme a rational function has a
  nonzero order of vanishing at only finitely many points.

## References

* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
* [Stacks Project, Tag 02RL](https://stacks.math.columbia.edu/tag/02RL)
-/

@[expose] public noncomputable section

universe u

namespace Ring

/-- An isomorphism of rings preserves the order of vanishing. -/
theorem ord_ringEquiv {R T : Type*} [CommRing R] [CommRing T] (φ : R ≃+* T) (x : R) :
    ord R x = ord T (φ x) := by
  have hspan : Ideal.span {φ x} = (Ideal.span {x}).map (φ : R →+* T) := by
    simp [Ideal.map_span]
  change Module.length R (R ⧸ Ideal.span {x}) = Module.length T (T ⧸ Ideal.span {φ x})
  refine Module.length_eq_of_surjective_of_addEquiv (φ : R →+* T) φ.surjective
    (Ideal.quotientEquiv (Ideal.span {x}) (Ideal.span {φ x}) φ hspan).symm.toAddEquiv ?_
  intro r n
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective n
  change Ideal.Quotient.mk (Ideal.span {x}) (φ.symm (φ r * m)) =
    Ideal.Quotient.mk (Ideal.span {x}) (r * φ.symm m)
  rw [map_mul, φ.symm_apply_apply]

/-- An isomorphism of one-dimensional Noetherian domains and a compatible isomorphism of their
fraction fields preserve the order of vanishing. -/
theorem ordFrac_ringEquiv {R S K L : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [CommRing S] [IsDomain S] [IsNoetherianRing S] [Ring.KrullDimLE 1 S]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) (E : K ≃+* L)
    (h : ∀ r : R, E (algebraMap R K r) = algebraMap S L (e r)) (f : K) :
    ordFrac S (E f) = ordFrac R f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀]
  simp only [h]
  have hb' : e b ∈ nonZeroDivisors S := map_mem_nonZeroDivisors e e.injective hb
  by_cases ha : a = 0
  · simp [ha]
  have ha₀ : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  have ha' : e a ∈ nonZeroDivisors S := map_mem_nonZeroDivisors e e.injective ha₀
  rw [← IsFractionRing.mk'_mk_eq_div hb, ← IsFractionRing.mk'_mk_eq_div hb',
    ordFrac_eq_div S ⟨e a, ha'⟩ ⟨e b, hb'⟩, ordFrac_eq_div R ⟨a, ha₀⟩ ⟨b, hb⟩,
    ordMonoidWithZeroHom_eq_ord ha', ordMonoidWithZeroHom_eq_ord ha₀,
    ordMonoidWithZeroHom_eq_ord hb', ordMonoidWithZeroHom_eq_ord hb,
    ← ord_ringEquiv e a, ← ord_ringEquiv e b]

end Ring

namespace AlgebraicGeometry.Scheme

/-- The top open of a nonempty scheme is nonempty. -/
instance instNonemptyTop (X : Scheme.{u}) [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨‹Nonempty X›.some, trivial⟩⟩

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The order of vanishing of the constant rational function `1` is zero at every point. -/
@[simp]
theorem ord_one (x : X) : X.ord (1 : X.functionField) x = 0 := by
  have h := X.ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  lia

/-- The order of vanishing of an inverse is the negative of the order of vanishing. -/
theorem ord_inv {f : X.functionField} (hf : f ≠ 0) (x : X) : X.ord f⁻¹ x = -X.ord f x := by
  have h := X.ord_mul (x := x) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one] at h
  lia

/-- The order of vanishing of the `m`-th power of a nonzero rational function is `m` times its order
of vanishing. -/
theorem ord_pow {g : X.functionField} (hg : g ≠ 0) (m : ℕ) (x : X) :
    X.ord (g ^ m) x = m * X.ord g x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, X.ord_mul (pow_ne_zero m hg) hg, ih]
    push_cast
    ring

/-- On a compact scheme a rational function has a nonzero order of vanishing at only finitely many
points. -/
theorem finite_support_ord [CompactSpace X] (f : X.functionField) :
    (Function.support (X.ord f)).Finite := by
  simpa using (DCAG.Chow.locallyFiniteSupport_ord X f).finite_inter_support_of_isCompact
    (W := (Set.univ : Set X)) isCompact_univ

end AlgebraicGeometry.Scheme
