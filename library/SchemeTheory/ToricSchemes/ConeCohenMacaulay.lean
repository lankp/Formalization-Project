/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.MonoidRing
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Mathlib.RingTheory.Localization.Integer
import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Ring
import SchemeTheory.ToricSchemes.ConeVertex

/-!
# The ring of the lattice points of a dual cone is Cohen-Macaulay

Let `S` be the monoid of the points of a lattice at which finitely many linear forms are
nonnegative.  The ring $k[S]$ is Cohen-Macaulay for every field `k`.  The proof is Danilov's: the
local ring at the vertex has the right depth.  Two reductions lead there.  If the forms have common
zeros, then $k[S]$ is a ring of Laurent polynomials over the ring of a cone with vertex: the product
with a torus of [Dan78, 3.3].  A prime ideal that does not contain all $χ^m$ with `m ≠ 0` comes from
the localization at some $χ^m$, which is the ring of the forms that vanish at `m` ([Dan78, 2.6.1]),
and these are fewer.

## Main results

* `DCAG.Toric.isCohenMacaulay_addMonoidAlgebra`: $k[S]$ is Cohen-Macaulay.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, cone, monoid algebra, Cohen-Macaulay ring
-/

public section

open Module AddMonoidAlgebra

namespace DCAG.Toric

universe u

/-! ### The vertex -/

section Vertex

variable {r : ℕ} {M : Type*} [AddCommGroup M] (b : Basis (Fin r) ℤ M)

/-- The coordinates of a lattice point as rational numbers. -/
private def coordinates : M →+ (Fin r → ℚ) where
  toFun u i := b.repr u i
  map_zero' := by ext; simp
  map_add' u v := by ext; simp

/-- The extension of a form on the lattice. -/
private noncomputable def extendForm (f : Dual ℤ M) : Dual ℚ (Fin r → ℚ) :=
  ∑ l, (f (b l) : ℚ) • LinearMap.proj l

private theorem extendForm_coordinates (f : Dual ℤ M) (u : M) :
    extendForm b f (coordinates b u) = f u := by
  conv_rhs => rw [← b.sum_repr u, map_sum]
  simp [extendForm, coordinates, mul_comm]

private theorem coordinates_injective : Function.Injective (coordinates b) := fun _ _ h ↦
  b.repr.injective (Finsupp.ext fun i ↦ Int.cast_injective (α := ℚ) (congrFun h i))

private theorem exists_nsmul_mem_range (v : Fin r → ℚ) :
    ∃ n : ℕ, 0 < n ∧ n • v ∈ (coordinates b).range := by
  refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ ↦ (v i).den_pos,
    ∑ i, ((v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)) • b i, ?_⟩
  ext i
  have h1 : (v i) * (v i).den = (v i).num := Rat.mul_den_eq_num _
  simp only [coordinates, AddMonoidHom.coe_mk, ZeroHom.coe_mk, b.repr_sum_self, Pi.smul_apply,
    nsmul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  push_cast
  rw [← h1]
  ring

variable {ι : Type} [Finite ι] {S : AddSubmonoid M} {w : ι → Dual ℤ M}

/-- The local ring of $k[S]$ at the vertex is Cohen-Macaulay. -/
private theorem isMaximalCohenMacaulay_of_forall_mem (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u)
    [Module.Finite ℤ M] [Module.Free ℤ M] (hw : ∀ u, (∀ i, w i u = 0) → u = 0)
    (k : Type u) [Field k]
    (p : Ideal k[S]) [p.IsPrime] (hp : ∀ u ≠ 0, (single u 1 : k[S]) ∈ p) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  let b := Module.finBasis ℤ M
  let w' (i) := extendForm b (w i)
  let e₀ : S → coneMonoid w' (coordinates b).range := fun u ↦
    ⟨coordinates b u, ⟨u, rfl⟩, fun i ↦ by
      simpa [w', extendForm_coordinates] using (hS _).1 u.2 i⟩
  have he : Function.Bijective e₀ := by
    refine ⟨fun u v h ↦ Subtype.ext (coordinates_injective b (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨u, rfl⟩, hu⟩
    exact ⟨⟨u, (hS u).2 fun i ↦ by simpa [w', extendForm_coordinates] using hu i⟩, rfl⟩
  let e : S ≃+ coneMonoid w' (coordinates b).range :=
    .mk' (.ofBijective e₀ he) fun u v ↦ Subtype.ext (map_add (coordinates b) _ _)
  let E : k[S] ≃ₐ[k] k[coneMonoid w' (coordinates b).range] := domCongr k k e
  let E' : k[coneMonoid w' (coordinates b).range] ≃+* k[S] := E.symm.toRingEquiv
  have : Algebra.FiniteType k k[S] := finiteType_addMonoidAlgebra k hS
  have : Algebra.FiniteType k k[coneMonoid w' (coordinates b).range] := .equiv ‹_› E
  refine .of_comap_ringEquiv E' p (isMaximalCohenMacaulay_of_vertex (k := k) (w := w')
    (M := (coordinates b).range)
    (fun v hv ↦ ?_) (exists_nsmul_mem_range b) (fun i ↦ ⟨1, one_pos, ?_⟩)
    (p.comap E') (fun u hu ↦ ?_))
  · obtain ⟨n, hn, u, hu⟩ := exists_nsmul_mem_range b v
    have h2 : u = 0 := hw u fun i ↦ by
      have h3 := extendForm_coordinates b (w i) u
      rw [hu, map_nsmul, hv i, smul_zero] at h3
      exact_mod_cast h3.symm
    rw [h2, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hu
    exact (smul_eq_zero.1 hu.symm).resolve_left (by exact_mod_cast hn.ne')
  · rintro _ ⟨u, rfl⟩
    exact ⟨w i u, by simp [w', extendForm_coordinates]⟩
  · rw [Ideal.mem_comap]
    have h2 : E' (single u 1) = single (e.symm u) 1 := domCongr_single (R := k) e.symm u 1
    rw [h2]
    exact hp _ (by simpa using hu)

end Vertex

/-! ### The localization at a monomial -/

section Localization

variable {M : Type*} [AddCommGroup M] {ι : Type*} {S : AddSubmonoid M} {w : ι → Dual ℤ M}

/-- The points at which the forms that vanish at `m` are nonnegative. -/
def localMonoid (w : ι → Dual ℤ M) (m : M) : AddSubmonoid M where
  carrier := {u | ∀ i : {i // w i m = 0}, 0 ≤ w i u}
  zero_mem' := by simp
  add_mem' hu hv i := by simpa using add_nonneg (hu i) (hv i)

theorem mem_localMonoid {m u : M} : u ∈ localMonoid w m ↔ ∀ i : {i // w i m = 0}, 0 ≤ w i u := .rfl

/-- If the ring of the forms that vanish at `m ∈ S` is Cohen-Macaulay, then so is the local ring of
$k[S]$ at a prime ideal that does not contain $χ^m$: the localization at $χ^m$ is that ring
([Dan78, 2.6.1]). -/
private theorem isMaximalCohenMacaulay_of_notMem [Finite ι] (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u)
    (k : Type*) [Field k] (m : S)
    (h : Module.IsCohenMacaulay k[localMonoid w (m : M)] k[localMonoid w (m : M)]) (p : Ideal k[S])
    [p.IsPrime] (hp : (single m 1 : k[S]) ∉ p) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  cases nonempty_fintype ι
  have hle : S ≤ localMonoid w (m : M) := fun u hu i ↦ (hS u).1 hu i
  let f : S →+ localMonoid w (m : M) := AddSubmonoid.inclusion hle
  let := (mapDomainRingHom k f).toAlgebra
  have h1 := isLocalization_mapDomain (R := k) f (AddSubmonoid.inclusion_injective hle)
    (AddSubmonoid.multiples m) ?_ ?_
  · refine h.isMaximalCohenMacaulay_of_disjoint
      ((AddSubmonoid.toSubmonoid (AddSubmonoid.multiples m)).map (of k S)) p ?_
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ h2
    refine hp (Ideal.IsPrime.mem_of_pow_mem ‹_› n ?_)
    rw [single_pow, one_pow]
    exact h2
  · rintro _ ⟨n, rfl⟩
    refine ⟨⟨f (n • m), ⟨-(n • (m : M)), fun i ↦ by simp [i.2]⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [f]
  · intro x
    let n := ∑ i, (w i x).natAbs
    have h2 : (x : M) + n • (m : M) ∈ S := (hS _).2 fun i ↦ by
      by_cases hi : w i m = 0
      · simpa [hi] using x.2 ⟨i, hi⟩
      · have h3 : 0 < w i m := lt_of_le_of_ne ((hS _).1 m.2 i) (Ne.symm hi)
        have h4 : (w i x).natAbs ≤ n :=
          Finset.single_le_sum (f := fun i ↦ (w i x).natAbs) (by simp) (Finset.mem_univ i)
        rw [map_add, map_nsmul, nsmul_eq_mul]
        nlinarith [neg_abs_le (w i x), Int.natCast_natAbs (w i x), (Int.ofNat_le.2 h4)]
    exact ⟨⟨_, h2⟩, n • m, ⟨n, rfl⟩, by ext; simp [f]⟩

end Localization

/-! ### Forms with common zeros -/

section Lineality

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type*} [Finite ι]
  {S : AddSubmonoid M} {w : ι → Dual ℤ M}

/-- The monoid ring over a Noetherian Cohen-Macaulay ring of a lattice is Cohen-Macaulay. -/
private theorem isCohenMacaulay_addMonoidAlgebra_lattice {R : Type*} [CommRing R]
    [IsNoetherianRing R]
    (h : Module.IsCohenMacaulay R R) :
    Module.IsCohenMacaulay R[(Empty → ℕ) × M] R[(Empty → ℕ) × M] := by
  obtain ⟨d, _, T, _, -⟩ := exists_isLocalization M Empty R
  exact (h.mvPolynomial (Empty ⊕ Fin d)).of_isLocalization T

/-- The values of the forms. -/
private def values (w : ι → Dual ℤ M) : M →ₗ[ℤ] ι → ℤ := .pi w

/-- The monoid of the nonnegative values of the forms. -/
private def valuesMonoid (w : ι → Dual ℤ M) : AddSubmonoid (LinearMap.range (values w)) where
  carrier := {q | ∀ i, 0 ≤ (q : ι → ℤ) i}
  zero_mem' := by simp
  add_mem' hu hv i := by simpa using add_nonneg (hu i) (hv i)

omit [Module.Free ℤ M] [Finite ι] in
/-- `S` is the product of the monoid of the values and the lattice of the common zeros. -/
private theorem exists_addEquiv (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) :
    Nonempty (((Empty → ℕ) × LinearMap.ker (values w)) × valuesMonoid w ≃+ S) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (values w).rangeRestrict .id
    (values w).surjective_rangeRestrict
  have hs' (q) : values w (s q) = q := congr(($(LinearMap.congr_fun hs q) : ι → ℤ))
  let f₀ (x : ((Empty → ℕ) × LinearMap.ker (values w)) × valuesMonoid w) : M := x.1.2 + s x.2
  have hf₀ (x) : values w (f₀ x) = (x.2 : LinearMap.range (values w)) := by
    simp [f₀, hs']
  let f (x) : S := ⟨f₀ x, (hS _).2 fun i ↦ (x.2.2 i).trans_eq (congrFun (hf₀ x) i).symm⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun u ↦ ?_⟩
    · have h1 : f₀ x = f₀ y := congr(($h : M))
      have h2 : x.2 = y.2 := Subtype.ext (Subtype.ext (by rw [← hf₀, ← hf₀, h1]))
      have h3 : x.1.2 = y.1.2 := Subtype.ext (by simpa [f₀, h2] using h1)
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) h3) h2
    · let q : LinearMap.range (values w) := ⟨values w u, u, rfl⟩
      refine ⟨⟨⟨0, u - s q, ?_⟩, ⟨q, (hS u).1 u.2⟩⟩, Subtype.ext (by simp [f, f₀])⟩
      rw [LinearMap.mem_ker, map_sub, hs', sub_self]
  exact ⟨.mk' (.ofBijective f hf) fun x y ↦ Subtype.ext (by simp [f, f₀]; abel)⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Finite ι] in
private theorem mem_valuesMonoid {q : LinearMap.range (values w)} : q ∈ valuesMonoid w ↔
    ∀ i, 0 ≤ (LinearMap.proj i ∘ₗ (LinearMap.range (values w)).subtype : Dual ℤ _) q := .rfl

/-- $k[S]$ is Cohen-Macaulay if the ring of the monoid of the values is. -/
private theorem isCohenMacaulay_of_valuesMonoid (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) (k : Type*)
    [Field k] (h : Module.IsCohenMacaulay k[valuesMonoid w] k[valuesMonoid w]) :
    Module.IsCohenMacaulay k[S] k[S] := by
  obtain ⟨e⟩ := exists_addEquiv hS
  have : Algebra.FiniteType k k[valuesMonoid w] :=
    finiteType_addMonoidAlgebra k fun q ↦ mem_valuesMonoid (w := w)
  have : IsNoetherianRing k[valuesMonoid w] := Algebra.FiniteType.isNoetherianRing k _
  exact .of_ringEquiv (curryRingEquiv.symm.trans (domCongr k k e).toRingEquiv)
    (isCohenMacaulay_addMonoidAlgebra_lattice (M := LinearMap.ker (values w)) h)

end Lineality

/-- $k[S]$ is Cohen-Macaulay, by induction on the number of the forms. -/
private theorem isCohenMacaulay_of_card (k : Type u) [Field k] (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type} [Finite ι]
      {S : AddSubmonoid M} {w : ι → Dual ℤ M}, (∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) → Nat.card ι = n →
      Module.IsCohenMacaulay k[S] k[S] := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro M _ _ _ ι _ S w hS hn
  refine isCohenMacaulay_of_valuesMonoid hS k <|
    DCAG.CohenMacaulay.BaseFieldExtension.isCohenMacaulay_self_iff.2 fun p _ ↦ ?_
  by_cases h : ∃ q : valuesMonoid w, q ≠ 0 ∧ (single q 1 : k[valuesMonoid w]) ∉ p
  · obtain ⟨q, hq, hp⟩ := h
    refine isMaximalCohenMacaulay_of_notMem (fun _ ↦ mem_valuesMonoid) k q
      (ih _ ?_ (fun _ ↦ mem_localMonoid) rfl) p hp
    obtain ⟨i, hi⟩ : ∃ i, ((q : LinearMap.range (values w)) : ι → ℤ) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hq (Subtype.ext (Subtype.ext (funext h)))
    exact hn ▸ Finite.card_subtype_lt (x := i) hi
  · push Not at h
    exact isMaximalCohenMacaulay_of_forall_mem (fun _ ↦ mem_valuesMonoid)
      (fun _ hq ↦ Subtype.ext (funext fun i ↦ hq i)) k p h

/-- **Theorem 3.4** of [Dan78]: the ring $k[S]$ of the monoid `S` of the lattice points at which
finitely many linear forms are nonnegative is Cohen-Macaulay, for every field `k`. -/
theorem isCohenMacaulay_addMonoidAlgebra {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {ι : Type*} [Finite ι] {S : AddSubmonoid M} {w : ι → Dual ℤ M}
    (hS : ∀ u, u ∈ S ↔ ∀ i, 0 ≤ w i u) (k : Type*) [Field k] :
    Module.IsCohenMacaulay k[S] k[S] := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hS' (u) : u ∈ S ↔ ∀ i, 0 ≤ w (e.symm i) u := (hS u).trans (e.symm.forall_congr_right).symm
  exact isCohenMacaulay_of_valuesMonoid hS' k
    (isCohenMacaulay_of_card k _ (fun _ ↦ mem_valuesMonoid) rfl)

end DCAG.Toric
