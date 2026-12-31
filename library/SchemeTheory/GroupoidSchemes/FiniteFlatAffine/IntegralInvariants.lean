/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/IntegralInvariants.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantNorm

/-!
# Integrality of an affine groupoid scheme over its invariant functions

Let `G` be a groupoid scheme with affine object and arrow schemes and with finite locally free
source and target. The norm of `1 - x X` along the source of the groupoid over the affine line is
an invariant polynomial with constant coefficient `1` divisible by `1 - x X`. Its reflection is
monic and annihilates `x`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isIntegral_invariantRing`: the functions on the object scheme
  are integral over the invariant functions.

## References

* [Stacks Project, Tag 03BJ](https://stacks.math.columbia.edu/tag/03BJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u v

namespace RingHom

/-- A polynomial with the same image under two ring maps has its coefficients in their
equalizer. -/
private theorem polynomial_descends_to_eqLocus {A B : Type*} [CommRing A] [CommRing B]
    (s t : A →+* B) (p : Polynomial A) (h : p.map s = p.map t) :
    ∃ q : Polynomial (s.eqLocus t), q.map (Subring.subtype (s.eqLocus t)) = p := by
  have hc (n : ℕ) : p.coeff n ∈ s.eqLocus t := by
    change s (p.coeff n) = t (p.coeff n)
    simpa only [Polynomial.coeff_map] using congrArg (fun q : Polynomial B ↦ q.coeff n) h
  refine ⟨p.toSubring (s.eqLocus t) ?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hc n
  · exact Polynomial.map_toSubring p (s.eqLocus t) _

/-- An element annihilated by a monic polynomial whose coefficients lie in the equalizer of two
ring maps is integral over that equalizer. -/
theorem isIntegral_of_monic_polynomial_invariant {A B : Type*} [CommRing A] [CommRing B]
    (s t : A →+* B) (x : A) (p : Polynomial A) (hp : p.Monic) (hroot : p.eval x = 0)
    (hinv : p.map s = p.map t) :
    (Subring.subtype (s.eqLocus t)).IsIntegralElem x := by
  obtain ⟨q, hq⟩ := polynomial_descends_to_eqLocus s t p hinv
  refine ⟨q, Polynomial.monic_of_injective (Subring.subtype_injective (s.eqLocus t))
    (hq ▸ hp), ?_⟩
  change Polynomial.eval₂ (Subring.subtype (s.eqLocus t)) x q = 0
  rw [← Polynomial.eval_map, hq]
  exact hroot

end RingHom

namespace Polynomial

/-- Reflecting a multiple of `1 - xX` with constant coefficient one gives a monic polynomial
annihilating `x`. -/
theorem monic_relation_of_divisor {A : Type*} [CommRing A] (x : A) (p : A[X])
    (hp : p.coeff 0 = 1) (hd : 1 - C x * X ∣ p) :
    ∃ N : ℕ, (p.reflect N).Monic ∧ (p.reflect N).eval x = 0 := by
  classical
  obtain ⟨q, hq⟩ := hd
  have hb : (1 - C x * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simpa using (natDegree_X_le (R := A)))
  have hdeg : p.natDegree ≤ 1 + q.natDegree := by
    rw [hq]
    exact natDegree_mul_le.trans (Nat.add_le_add_right hb _)
  refine ⟨1 + q.natDegree, ?_, ?_⟩
  · refine monic_of_natDegree_le_of_coeff_eq_one (1 + q.natDegree)
      (natDegree_reflect_le.trans (max_le le_rfl hdeg)) ?_
    simpa only [coeff_reflect, revAt_le le_rfl, Nat.sub_self] using hp
  · rw [hq, reflect_mul _ _ hb le_rfl, eval_mul]
    have hlin : (reflect 1 (1 - C x * X)).eval x = 0 := by
      simp [reflect_sub, reflect_C_mul]
    rw [hlin, zero_mul]

end Polynomial

/-- The isomorphism `A[X] ≃ A ⊗[R] R[X]` is natural in the algebra `A`. -/
private theorem polyEquivTensor_symm_map {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (z : A ⊗[R] Polynomial R) :
    (polyEquivTensor R B).symm (Algebra.TensorProduct.map f (AlgHom.id R _) z) =
      ((polyEquivTensor R A).symm z).map f.toRingHom := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, Polynomial.map_add]
  | tmul a p => simp [Polynomial.smul_eq_C_mul, Polynomial.map_map]

/-- Let `t` be a second ring map from the base of a finite projective algebra, let `ε` be a
retraction of both structure maps and let `z` have the same image under both. Then `1 - a z` divides
the norm of `t (1 - a z)`, and every ring map killing `z` sends this norm to `1`. -/
private theorem map_det_lmul_one_sub_mul {R B : Type u} {T : Type v} [CommRing R] [CommRing B]
    [CommRing T] [Algebra R B] [Module.Finite R B] [Module.Projective R B] (t : R →+* B)
    (ε : B →ₐ[R] R) (hε : ∀ r, ε (t r) = r) (h : R →+* T) {z : R} (hz : algebraMap R B z = t z)
    (hz₀ : h z = 0) (a : R) :
    h (ProjectiveDeterminant.det (Algebra.lmul R B (t (1 - a * z)))) = 1 ∧
      1 - a * z ∣ ProjectiveDeterminant.det (Algebra.lmul R B (t (1 - a * z))) := by
  refine ⟨?_, by simpa only [hε] using ProjectiveDeterminant.map_dvd_det_lmul ε (t (1 - a * z))⟩
  have hlin : Algebra.lmul R B (t (1 - a * z)) =
      LinearMap.id + (-z) • Algebra.lmul R B (t a) := by
    have ht : t (1 - a * z) = 1 - t a * algebraMap R B z := by rw [map_sub, map_one, map_mul, hz]
    ext b
    simp only [ht, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smul_apply]
    rw [Algebra.smul_def, map_neg]
    ring
  rw [hlin]
  exact ProjectiveDeterminant.map_det_id_add_smul_eq_one h (-z) (by rw [map_neg, hz₀, neg_zero]) _

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
  [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]

omit [IsAffine G.arrows.left] [IsFiniteLocallyFree G.target.left] in
/-- For an invariant function `z` and a ring homomorphism `h` with `h z = 0`, the function
`1 - x z` divides an invariant function `d` with `h d = 1`. -/
private theorem exists_invariant_dvd {T : Type*} [CommRing T] (h : Γ(G.objects.left, ⊤) →+* T)
    (x z : Γ(G.objects.left, ⊤)) (hz : sourceMap G z = targetMap G z) (hz₀ : h z = 0) :
    ∃ d, sourceMap G d = targetMap G d ∧ h d = 1 ∧ 1 - x * z ∣ d := by
  let := (sourceMap G).toAlgebra
  obtain ⟨_, _, hinv⟩ := det_lmul_targetMap_mem_invariantRing G (1 - x * z)
  let ε : Γ(G.arrows.left, ⊤) →ₐ[Γ(G.objects.left, ⊤)] Γ(G.objects.left, ⊤) :=
    { G.identity.left.appTop.hom with
      commutes' := RingHom.congr_fun
        (appTop_comp_of_section _ _ (identity_left_comp_source_left G)) }
  exact ⟨_, hinv, map_det_lmul_one_sub_mul (targetMap G) ε
    (RingHom.congr_fun (appTop_comp_of_section _ _ (identity_left_comp_target_left G)))
    h hz hz₀ x⟩

/-- Every function `x` on the object scheme has an invariant polynomial with constant coefficient
`1` which is a multiple of `1 - x X`. -/
private theorem exists_invariant_polynomial_dvd (x : Γ(G.objects.left, ⊤)) :
    ∃ p : Polynomial Γ(G.objects.left, ⊤), p.map (sourceMap G) = p.map (targetMap G) ∧
      p.coeff 0 = 1 ∧ 1 - Polynomial.C x * Polynomial.X ∣ p := by
  let := invariantRingAlgebraArrow G
  obtain ⟨H⟩ := exists_affineInvariantBaseChange G (Polynomial (invariantRing G))
  let eO := H.objectRingEquiv.trans (polyEquivTensor (invariantRing G) _).symm.toRingEquiv
  let eA := H.arrowRingEquiv.trans (polyEquivTensor (invariantRing G) _).symm.toRingEquiv
  have hs v : eA (sourceMap H.groupoid v) = (eO v).map (sourceMap G) :=
    (congrArg _ (H.arrowRingEquiv_sourceMap v)).trans (polyEquivTensor_symm_map (sourceAlgHom G) _)
  have ht v : eA (targetMap H.groupoid v) = (eO v).map (targetMap G) :=
    (congrArg _ (H.arrowRingEquiv_targetMap v)).trans (polyEquivTensor_symm_map (targetAlgHom G) _)
  have : IsAffine H.groupoid.objects.left := IsAffine.of_isIso H.objectsIso.hom
  have : IsFiniteLocallyFree H.groupoid.source.left := H.source_isFiniteLocallyFree
  obtain ⟨d, hinv, hd, hdvd⟩ := exists_invariant_dvd H.groupoid
    (Polynomial.constantCoeff.comp eO.toRingHom) (eO.symm (Polynomial.C x)) (eO.symm Polynomial.X)
    (eA.injective ((hs _).trans (by simp [ht]))) (by simp)
  exact ⟨eO d, (hs d).symm.trans ((congrArg eA hinv).trans (ht d)), hd,
    by simpa using map_dvd eO hdvd⟩

/-- For an affine groupoid scheme with finite locally free source and target, the ring of global
functions on the object scheme is integral over its subring of invariant functions. -/
@[stacks 03BJ, sga "3 V 4.1" "more general"]
theorem isIntegral_invariantRing : (Subring.subtype (invariantRing G)).IsIntegral := by
  intro x
  obtain ⟨p, hinv, hp, hd⟩ := exists_invariant_polynomial_dvd G x
  obtain ⟨N, hmonic, hroot⟩ := Polynomial.monic_relation_of_divisor x p hp hd
  refine RingHom.isIntegral_of_monic_polynomial_invariant _ _ x (p.reflect N) hmonic hroot ?_
  rw [← Polynomial.reflect_map, ← Polynomial.reflect_map]
  exact congrArg _ hinv

end AlgebraicGeometry.GroupoidScheme

end

end
