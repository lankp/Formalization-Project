/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Preliminaries.CommutativeAlgebra.LocalRing.ResidueFieldSurjective
public import Preliminaries.CommutativeAlgebra.OrderOfVanishing.ResidualCokernel
public import Preliminaries.CommutativeAlgebra.PowerSeries.OneSubPow
public import Preliminaries.CommutativeAlgebra.Regular.QuotientSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberBaseChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ExtHypersurfaceResidueField

/-!
# Betti numbers of the residue field over a hypersurface quotient

Let $(Q, \mathfrak n, k)$ be a Noetherian local ring and $f \in \mathfrak n^2$ a regular element,
$R = Q/(f)$.  Then $\beta_n^R(k) = \sum_{2i \le n} \beta_{n-2i}^Q(k)$, that is
$P^R_k(t)\,(1 - t^2) = P^Q_k(t)$.

## Main results

* `IsLocalRing.bettiNumber_residueField_quotient_span_singleton`: the Betti numbers.
* `IsLocalRing.poincareSeries_residueField_mul_one_sub_sq`: the Poincaré series, for a surjection
  $Q \to R$ with kernel $(f)$.
* `IsLocalRing.poincareSeries_residueField_mul_one_sub_sq_pow`: the same along a regular sequence.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 3.3.5 (2).

## Tags

Betti number, Poincaré series, hypersurface
-/

public section

universe u

open CategoryTheory Abelian IsLocalRing

namespace IsLocalRing

variable {Q : Type u} [CommRing Q] [IsLocalRing Q]

/-- A finite module over a local ring annihilated by the maximal ideal has finite length. -/
theorem length_ne_top_of_finite_of_smul_eq_zero (M : Type*) [AddCommGroup M] [Module Q M]
    [Module.Finite Q M] (hM : ∀ a ∈ maximalIdeal Q, ∀ x : M, a • x = 0) :
    Module.length Q M ≠ ⊤ := by
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' Q M
  let h : Fin m → (ResidueField Q →ₗ[Q] M) := fun i ↦
    Submodule.liftQ (maximalIdeal Q) (LinearMap.toSpanSingleton Q M (g (Pi.single i 1)))
      fun a ha ↦ hM a ha _
  let H : (Fin m → ResidueField Q) →ₗ[Q] M := ∑ i, h i ∘ₗ LinearMap.proj i
  have hH : Function.Surjective H := fun y ↦ by
    obtain ⟨v, rfl⟩ := hg y
    refine ⟨fun i ↦ residue Q (v i), ?_⟩
    rw [LinearMap.pi_apply_eq_sum_univ g v, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v i • g (Pi.single i 1) = v i • g fun j ↦ if i = j then 1 else 0
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  refine ne_top_of_le_ne_top ?_ (Module.length_le_of_surjective H hH)
  rw [Module.length_pi, DCAG.OrderOfVanishing.length_residueField, mul_one]
  simp

/-- Over a Noetherian local ring, $\operatorname{Ext}^n(k, k)$ has finite length. -/
theorem length_ext_residueField_ne_top [IsNoetherianRing Q] (n : ℕ) :
    Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField Q)) (ModuleCat.of Q (ResidueField Q)) n)
      ≠ ⊤ :=
  length_ne_top_of_finite_of_smul_eq_zero _ fun a ha x ↦ smul_ext_residueField_eq_zero _ n a ha x

variable (f : Q) [IsLocalRing (Q ⧸ Ideal.span {f})]

/-- Over `Q`, the Ext modules of the residue field of $Q/(f)$ and of the residue field of `Q`
have the same length. -/
theorem length_ext_residueField_quotient_eq (n : ℕ) :
    Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f})))
      (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f}))) n) =
    Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField Q)) (ModuleCat.of Q (ResidueField Q))
      n) := by
  let e := (ResidueField.linearEquivOfSurjective (R' := Q) (R := Q ⧸ Ideal.span {f})
    Ideal.Quotient.mk_surjective).toModuleIso
  exact ((LinearEquiv.length_eq (((linearExtFunctor Q (ModuleCat.{u} Q) n).mapIso e.op).app
      (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f})))).toLinearEquiv).trans
    (LinearEquiv.length_eq ((linearExtFunctorObj Q (ModuleCat.of Q (ResidueField Q)) n).mapIso
      e.symm).toLinearEquiv))

/-- For a Noetherian local ring $(Q, \mathfrak n, k)$ and a regular element
$f \in \mathfrak n^2$, the Betti numbers of `k` over $Q/(f)$ are
$\beta_n^{Q/(f)}(k) = \sum_{2i \le n} \beta_{n-2i}^Q(k)$. -/
theorem bettiNumber_residueField_quotient_span_singleton [IsNoetherianRing Q]
    (hf : IsSMulRegular Q f) (hf2 : f ∈ maximalIdeal Q ^ 2) (n : ℕ) :
    bettiNumber (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f})) n =
      ∑ j ∈ Finset.range (n + 1), if (n + j) % 2 = 0 then bettiNumber Q (ResidueField Q) j
        else 0 := by
  have h : ∀ j, Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f})))
      (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f}))) j) =
      (bettiNumber Q (ResidueField Q) j : ℕ∞) := fun j ↦ by
    rw [length_ext_residueField_quotient_eq, bettiNumber,
      ENat.natCast_toNat (length_ext_residueField_ne_top j)]
  rw [bettiNumber, length_ext_residueField_quotient_span_singleton_of_mem_sq f hf hf2 n]
  simp only [h]
  rw [← ENat.toNat_natCast (∑ j ∈ Finset.range (n + 1),
    if (n + j) % 2 = 0 then bettiNumber Q (ResidueField Q) j else 0)]
  congr 1
  push_cast
  rfl

/-- For a Noetherian local ring $(Q, \mathfrak n, k)$ and a regular element
$f \in \mathfrak n^2$: $P^{Q/(f)}_k(t)\,(1 - t^2) = P^Q_k(t)$. -/
theorem poincareSeries_residueField_quotient_span_singleton [IsNoetherianRing Q]
    (hf : IsSMulRegular Q f) (hf2 : f ∈ maximalIdeal Q ^ 2) :
    poincareSeries (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f})) *
        (1 - PowerSeries.X ^ 2) = poincareSeries Q (ResidueField Q) := by
  ext n
  rw [PowerSeries.coeff_mul_one_sub_X_sq, coeff_poincareSeries, coeff_poincareSeries]
  rcases n with _ | _ | m
  · simp [bettiNumber_residueField_quotient_span_singleton f hf hf2]
  · simp [bettiNumber_residueField_quotient_span_singleton f hf hf2, Finset.sum_range_succ]
  · have h1 : ¬(m + 2 + (m + 1)) % 2 = 0 := by lia
    have h2 : (m + 2 + (m + 2)) % 2 = 0 := by lia
    rw [ite_eq_left (by lia), coeff_poincareSeries, show m + 1 + 1 - 2 = m from rfl,
      bettiNumber_residueField_quotient_span_singleton f hf hf2 (m + 2),
      bettiNumber_residueField_quotient_span_singleton f hf hf2 m, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [h1, h2, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ (by
        rw [show (m + 2 + j) % 2 = (m + j) % 2 by lia] :
        (if (m + 2 + j) % 2 = 0 then bettiNumber Q (ResidueField Q) j else 0) =
          if (m + j) % 2 = 0 then bettiNumber Q (ResidueField Q) j else 0)]
    push_cast
    ring

/-- **[Avr98, Proposition 3.3.5 (2)] for the residue field.**  Let $Q \to R$ be a surjection of
local rings, `Q` Noetherian, whose kernel is generated by a regular element `f` of the square of
the maximal ideal of `Q`.  Then $P^R_k(t)\,(1 - t^2) = P^Q_k(t)$. -/
theorem poincareSeries_residueField_mul_one_sub_sq {Q R : Type u} [CommRing Q] [IsLocalRing Q]
    [IsNoetherianRing Q] [CommRing R] [IsLocalRing R] (φ : Q →+* R)
    (hφ : Function.Surjective φ) (f : Q) (hf : IsSMulRegular Q f)
    (hker : RingHom.ker φ = Ideal.span {f}) (hf2 : f ∈ maximalIdeal Q ^ 2) :
    poincareSeries R (ResidueField R) * (1 - PowerSeries.X ^ 2) =
      poincareSeries Q (ResidueField Q) := by
  let e : (Q ⧸ Ideal.span {f}) ≃+* R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have : Nontrivial (Q ⧸ Ideal.span {f}) := e.symm.injective.nontrivial
  have : IsLocalRing (Q ⧸ Ideal.span {f}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
  have : IsLocalHom (e : (Q ⧸ Ideal.span {f}) →+* R) :=
    IsLocalHom.of_surjective _ e.surjective
  have hm : (maximalIdeal (Q ⧸ Ideal.span {f})).map (e : (Q ⧸ Ideal.span {f}) →+* R) =
      maximalIdeal R :=
    eq_maximalIdeal ((Ideal.isMaximal_map_iff_of_bijective _ e.bijective).mpr inferInstance)
  have hk : Function.Surjective (ResidueField.map (e : (Q ⧸ Ideal.span {f}) →+* R)) := fun y ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := e.surjective r
    exact ⟨residue _ a, ResidueField.map_residue _ a⟩
  have hP : poincareSeries R (ResidueField R) =
      poincareSeries (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f})) :=
    PowerSeries.ext fun n ↦ by
      rw [coeff_poincareSeries, coeff_poincareSeries,
        bettiNumber_residueField_eq_of_flat (e : (Q ⧸ Ideal.span {f}) →+* R)
          (RingHom.Flat.of_bijective e.bijective) hm hk n]
  rw [hP, poincareSeries_residueField_quotient_span_singleton f hf hf2]

omit [IsLocalRing Q] in
/-- If the kernel of `φ` is generated by `r :: rs`, the kernel of the map induced by `φ` on
$Q/(r)$ is generated by the images of `rs`. -/
theorem ker_quotientLift_span_singleton_eq_ofList_map {R : Type*} [CommRing R] (φ : Q →+* R)
    {r : Q} {rs : List Q} (hker : RingHom.ker φ = Ideal.ofList (r :: rs))
    (hH : Ideal.span {r} ≤ RingHom.ker φ) :
    RingHom.ker (Ideal.Quotient.lift (Ideal.span {r}) φ hH) =
      Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [← Ideal.map_ofList, Ideal.ker_quotient_lift φ hH, hker, Ideal.ofList_cons, Ideal.map_sup,
    Ideal.map_quotient_self, bot_sup_eq]

/-- The quotient of a local ring by an element of its maximal ideal is a local ring.  AxiomMath
has this statement as `AlgebraicGeometry.isLocalRing_quotient_span_singleton`, in the module
`StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.ZeroSchemeSectionsLength` of
its third tier. -/
theorem isLocalRing_quotient_span_singleton_of_mem_maximalIdeal {r : Q} (hr : r ∈ maximalIdeal Q) :
    IsLocalRing (Q ⧸ Ideal.span {r}) :=
  have : Nontrivial (Q ⧸ Ideal.span {r}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
    (maximalIdeal.isMaximal Q).ne_top (top_le_iff.mp (h ▸
      (Ideal.span_singleton_le_iff_mem _).mpr hr))
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {r})) Ideal.Quotient.mk_surjective

/-- The image in a local quotient $Q/I$ of an element of $\mathfrak n^n$ lies in the `n`-th power
of the maximal ideal of $Q/I$. -/
theorem quotientMk_mem_maximalIdeal_pow {I : Ideal Q} [IsLocalRing (Q ⧸ I)] {b : Q} {n : ℕ}
    (hb : b ∈ maximalIdeal Q ^ n) : Ideal.Quotient.mk I b ∈ maximalIdeal (Q ⧸ I) ^ n := by
  have hloc : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal Q).map (Ideal.Quotient.mk I) ≤ maximalIdeal (Q ⧸ I) :=
    ((local_hom_TFAE (Ideal.Quotient.mk I)).out 1 3).mp hloc
  have hb' := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hb
  rw [Ideal.map_pow] at hb'
  exact Ideal.pow_right_mono hmap n hb'

/-- Let $Q \to R$ be a surjection of local rings, `Q` Noetherian, whose kernel is generated by a
`Q`-regular sequence of `c` elements of the square of the maximal ideal.  Then
$P^R_k(t)\,(1 - t^2)^c = P^Q_k(t)$ ([Avr98, Proposition 7.1.6] applied along the sequence, as in
the proof of [Avr98, Theorem 7.3.3]). -/
theorem poincareSeries_residueField_mul_one_sub_sq_pow {Q R : Type u} [CommRing Q]
    [IsLocalRing Q] [IsNoetherianRing Q] [CommRing R] [IsLocalRing R] (φ : Q →+* R)
    (hφ : Function.Surjective φ) (rs : List Q) (hrs : RingTheory.Sequence.IsRegular Q rs)
    (hker : RingHom.ker φ = Ideal.ofList rs) (hrs2 : ∀ r ∈ rs, r ∈ maximalIdeal Q ^ 2) :
    poincareSeries R (ResidueField R) * (1 - PowerSeries.X ^ 2) ^ rs.length =
      poincareSeries Q (ResidueField Q) := by
  induction hn : rs.length generalizing Q rs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hn
    rw [pow_zero, mul_one]
    refine poincareSeries_residueField_eq_of_bijective φ ⟨?_, hφ⟩
    rw [RingHom.injective_iff_ker_eq_bot, hker, Ideal.ofList_nil]
  | succ n ih =>
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have hr2 : r ∈ maximalIdeal Q ^ 2 := hrs2 r List.mem_cons_self
    have : IsLocalRing (Q ⧸ Ideal.span {r}) :=
      isLocalRing_quotient_span_singleton_of_mem_maximalIdeal (Ideal.pow_le_self two_ne_zero hr2)
    have hH : Ideal.span {r} ≤ RingHom.ker φ := by
      rw [hker, Ideal.ofList_cons]
      exact le_sup_left
    have hrs2' : ∀ a ∈ rs.map (Ideal.Quotient.mk (Ideal.span {r})),
        a ∈ maximalIdeal (Q ⧸ Ideal.span {r}) ^ 2 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact quotientMk_mem_maximalIdeal_pow (hrs2 b (List.mem_cons_of_mem r hb))
    have h1 := ih (Ideal.Quotient.lift (Ideal.span {r}) φ hH)
      (Ideal.Quotient.lift_surjective_of_surjective _ hH hφ) _
      hrs.map_quotient_span_singleton (ker_quotientLift_span_singleton_eq_ofList_map φ hker hH)
      hrs2' (by simpa using hn)
    have h2 := poincareSeries_residueField_mul_one_sub_sq (Ideal.Quotient.mk (Ideal.span {r}))
      Ideal.Quotient.mk_surjective r ((RingTheory.Sequence.isRegular_cons_iff Q r rs).mp hrs).1
      Ideal.mk_ker hr2
    rw [pow_succ, ← mul_assoc, h1, h2]

end IsLocalRing
