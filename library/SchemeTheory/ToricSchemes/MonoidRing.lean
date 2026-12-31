/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Preliminaries.CommutativeAlgebra.IntegralClosure.IntegrallyClosed
public import Preliminaries.CommutativeAlgebra.MonoidAlgebra.MapDomain

/-!
# The monoid ring of the lattice points of a dual cone

Let `M` be a lattice, `w i : M → ℤ` finitely many linear forms, and `S` the monoid of the `u : M`
with `0 ≤ w i u` for all `i`; for a rational polyhedral cone $\sigma$ the monoid $\sigma^\vee \cap
M$ has this form. The map `u ↦ ((w i u)_i, u)` embeds `S` into `ℕ^ι × M`, whose monoid ring is a
localization of a polynomial ring, and makes `R[S]` a direct summand; hence `R[S]` is normal.

## Main results

* `DCAG.Toric.fg_of_mem_iff`: `S` is finitely generated (Gordan's lemma).
* `DCAG.Toric.exists_algebra_exists_retraction`: `R[S]` is a direct summand of `R[ℕ^ι × M]`.
* `DCAG.Toric.isIntegrallyClosed_addMonoidAlgebra`: `R[S]` is integrally closed if `R` is.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, cone, monoid algebra, normal ring
-/

@[expose] public section

open Module AddMonoidAlgebra

namespace DCAG.Toric

variable {M ι : Type*} [AddCommGroup M] {S : AddSubmonoid M} {w : ι → Dual ℤ M}

/-- The homomorphism `u ↦ ((w i u)_i, u)` from `S` to `ℕ^ι × M`. -/
def valuesHom (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) : S →+ (ι → ℕ) × M where
  toFun u := (fun i ↦ (w i u).toNat, u)
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext i
    · simp [Int.toNat_add ((hS _).1 u.2 i) ((hS _).1 v.2 i)]
    · simp

theorem valuesHom_injective (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) :
    Function.Injective (valuesHom hS) := fun _ _ h ↦ Subtype.ext congr(($h).2)

/-- The complement of the image of `valuesHom` is stable under the image. -/
theorem mem_range_valuesHom_of_add (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) (u : S) (x : (ι → ℕ) × M)
    (h : valuesHom hS u + x ∈ Set.range (valuesHom hS)) : x ∈ Set.range (valuesHom hS) := by
  obtain ⟨v, hv⟩ := h
  have h2 : (v : M) = u + x.2 := congr(($hv).2)
  have h1 (i) : w i x.2 = x.1 i := by
    have := congr((($hv).1 i : ℤ))
    simp only [valuesHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply,
      Nat.cast_add, Int.toNat_of_nonneg ((hS _).1 u.2 i), Int.toNat_of_nonneg ((hS _).1 v.2 i)]
      at this
    rw [h2, map_add] at this
    lia
  refine ⟨⟨x.2, (hS _).2 fun i ↦ by simp [h1]⟩, ?_⟩
  ext i <;> simp [valuesHom, h1]

/-- **Gordan's lemma**: the monoid of the lattice points at which finitely many linear forms are
nonnegative is finitely generated. -/
theorem fg_of_mem_iff [Finite ι] [Module.Finite ℤ M] (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) :
    S.FG := by
  have : Module.Finite ℕ M := Module.Finite.iff_addMonoid_fg.2
    (AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›))
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' ℕ M
  let f : (ι → ℕ) × (Fin n → ℕ) →+ (ι → ℤ) :=
    (AddMonoidHom.mk' (fun u i ↦ w i u) (by intros; ext; simp)).comp
      (p.toAddMonoidHom.comp (AddMonoidHom.snd _ _))
  let g : (ι → ℕ) × (Fin n → ℕ) →+ (ι → ℤ) :=
    ((Nat.castAddMonoidHom ℤ).compLeft ι).comp (AddMonoidHom.fst _ _)
  have h : S = (f.eqLocusM g).map (p.toAddMonoidHom.comp (AddMonoidHom.snd _ _)) := by
    ext u
    simp only [hS, AddSubmonoid.mem_map, AddMonoidHom.mem_eqLocusM, Prod.exists]
    constructor
    · intro hu
      obtain ⟨a, rfl⟩ := hp u
      exact ⟨fun i ↦ (w i (p a)).toNat, a, by ext i; simp [f, g, hu i], rfl⟩
    · rintro ⟨v, a, h, rfl⟩ i
      have h : w i (p a) = v i := congrFun h i
      simp [h]
  rw [h]
  exact (AddSubmonoid.fg_eqLocusM f g).map _

variable (R : Type*) [CommRing R] [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M]

variable (ι M) in
/-- `R[ℕ^ι × M]` is the localization of a polynomial ring in finitely many variables at a
multiplicative set, which does not contain `0` if `R ≠ 0`. -/
theorem exists_isLocalization : ∃ (d : ℕ)
    (_ : Algebra (MvPolynomial (ι ⊕ Fin d) R) R[(ι → ℕ) × M])
    (T : Submonoid (MvPolynomial (ι ⊕ Fin d) R)), IsLocalization T R[(ι → ℕ) × M] ∧
      ((0 : MvPolynomial (ι ⊕ Fin d) R) ∈ T → Subsingleton R) := by
  let b := Module.finBasis ℤ M
  let f : (ι ⊕ Fin (finrank ℤ M) →₀ ℕ) →+ (ι → ℕ) × M :=
    { toFun x := (fun i ↦ x (.inl i), ∑ j, x (.inr j) • b j)
      map_zero' := by ext <;> simp
      map_add' x y := by ext <;> simp [add_smul, Finset.sum_add_distrib] }
  have hf : Function.Injective f := fun x y h ↦ by
    have h1 := congr(($h).1)
    have h2 := b.ext_elem_iff.1 congr(($h).2)
    ext (i | j)
    · exact congrFun h1 i
    · simpa [f, ← natCast_zsmul, b.repr_sum_self, Finsupp.single_apply] using h2 j
  let T : AddSubmonoid (ι ⊕ Fin (finrank ℤ M) →₀ ℕ) :=
    { carrier := {x | ∀ i, x (.inl i) = 0}
      zero_mem' := by simp
      add_mem' ha hb i := by simp [ha i, hb i] }
  refine ⟨_, _, _, isLocalization_mapDomain (R := R) f hf T ?_ ?_, ?_⟩
  · intro t ht
    refine ⟨⟨f t, (0, -(f t).2), ?_, ?_⟩, rfl⟩ <;> ext <;> simp [f, ht _]
  · rintro ⟨v, u⟩
    refine ⟨Finsupp.equivFunOnFinite.symm (Sum.elim v fun j ↦ (b.repr u j).toNat),
      Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun j ↦ (-b.repr u j).toNat), by simp [T], ?_⟩
    ext
    · simp [f]
    · refine b.ext_elem fun j ↦ ?_
      simp [f, ← natCast_zsmul, Finsupp.single_apply]
      lia
  · rintro ⟨x, -, h⟩
    have := congr(($h).coeff x.toAdd)
    exact subsingleton_of_zero_eq_one (by simpa using this.symm)


variable (ι M) in
/-- `R[ℕ^ι × M]` is a domain if `R` is. -/
theorem isDomain_addMonoidAlgebra_prod [IsDomain R] : IsDomain R[(ι → ℕ) × M] := by
  obtain ⟨d, _, T, _, h⟩ := exists_isLocalization M ι R
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦ not_subsingleton R (h h0))

variable (ι M) in
/-- `R[ℕ^ι × M]` is integrally closed if `R` is. -/
theorem isIntegrallyClosed_addMonoidAlgebra_prod [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed R[(ι → ℕ) × M] := by
  obtain ⟨d, _, T, _, h⟩ := exists_isLocalization M ι R
  have := MvPolynomial.isIntegrallyClosed R (ι ⊕ Fin d)
  exact isIntegrallyClosed_of_isLocalization _ T
    (le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦ not_subsingleton R (h h0))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Finite ι] in
/-- `R[S]` is a direct summand of `R[ℕ^ι × M]`. -/
theorem exists_algebra_exists_retraction (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) :
    ∃ (_ : Algebra R[S] R[(ι → ℕ) × M]) (ρ : R[(ι → ℕ) × M] →ₗ[R[S]] R[S]), ρ 1 = 1 := by
  let := (mapDomainRingHom R (valuesHom hS)).toAlgebra
  have h (a : R[S]) (b : R[(ι → ℕ) × M]) := comapDomainHom_mapDomain_mul (valuesHom hS)
    (valuesHom_injective hS) (mem_range_valuesHom_of_add hS) a b
  refine ⟨inferInstance, { comapDomainHom _ (valuesHom_injective hS) with map_smul' := h }, ?_⟩
  simpa using comapDomainHom_mapDomain (valuesHom hS) (valuesHom_injective hS) (1 : R[S])

omit [Module.Free ℤ M] in
/-- `R[S]` is a finitely generated `R`-algebra. -/
theorem finiteType_addMonoidAlgebra (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) :
    Algebra.FiniteType R R[S] := by
  have : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).2 (fg_of_mem_iff hS)
  infer_instance

/-- `R[S]` is integrally closed if `R` is. -/
theorem isIntegrallyClosed_addMonoidAlgebra [IsDomain R] [IsIntegrallyClosed R]
    (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) : IsIntegrallyClosed R[S] := by
  obtain ⟨_, ρ, hρ⟩ := exists_algebra_exists_retraction R hS
  have := isDomain_addMonoidAlgebra_prod M ι R
  have := isIntegrallyClosed_addMonoidAlgebra_prod M ι R
  exact .of_retraction ρ hρ

end DCAG.Toric
