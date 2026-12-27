/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Toric.Cone
import FourierMukai.ForMathlib.Geometry.Convex.Cone.FiniteUnion
import Mathlib.Tactic.Linarith

/-!
# Cutting a fan by hyperplanes

An element `u` of the lattice `M` cuts every cone of a fan `Δ` into three parts.  They form a fan
$Δ_u$, a refinement of `Δ`.  Every refinement of `Δ` becomes equal to `Δ` after both are cut by the
same finitely many elements of `M`.

## Main results

* `FourierMukai.Toric.isFan_cutFan`, `FourierMukai.Toric.isRefinement_cutFan`: $Δ_u$ is a fan and a
  refinement of `Δ`, [Lan26m, Lemma B.3].
* `FourierMukai.Toric.IsRefinement.exists_foldl_cutFan_eq`: a common sequence of cuts of a fan and a
  refinement, [Lan26m, Lemma B.4].

## References

* [Lan26m] P. Lank, Lemmas B.3 and B.4.

## Tags

fan, refinement, hyperplane
-/

@[expose] public section

open scoped TensorProduct

namespace FourierMukai.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {M : Type*} [AddCommGroup M] {Δ Δ' Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))}
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

theorem signedHalfSpace_neg (u : M) (s : SignType) :
    signedHalfSpace (K := K) (-u) s = signedHalfSpace u (-s) := by
  ext v
  obtain rfl | rfl | rfl := s.trichotomy <;> simp

theorem cutFan_neg (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) (u : M) :
    cutFan Δ (-u) = cutFan Δ u := by
  ext τ
  simp only [mem_cutFan, signedHalfSpace_neg]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ (Equiv.neg SignType).exists_congr_left.trans
    (by simp)

/-- The refinements of a fan form a preorder. -/
theorem IsRefinement.trans (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ) :
    IsRefinement Δ'' Δ where
  exists_le ρ hρ := by
    obtain ⟨τ, hτ, h1⟩ := h'.exists_le ρ hρ
    obtain ⟨σ, hσ, h2⟩ := h.exists_le τ hτ
    exact ⟨σ, hσ, h1.trans h2⟩
  iUnion_eq := h'.iUnion_eq.trans h.iUnion_eq

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Let `Δ'` be a refinement of a fan `Δ`.  The intersection of a cone `τ` of `Δ'` with a cone `σ`
of `Δ` is cut out from every cone `σ'` of `Δ` that contains `τ` by an element `m` of $S_{σ'}$, and
it is a cone of `Δ'`. -/
theorem IsFan.exists_inf_signedHalfSpace_eq [IsFan Δ] [IsFan Δ'] (hτ : τ ∈ Δ') (hσ : σ ∈ Δ)
    {σ' : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hσ' : σ' ∈ Δ) (h : τ ≤ σ') :
    ∃ m ∈ dualMonoid σ', σ' ⊓ signedHalfSpace m 0 = σ' ⊓ σ ∧ τ ⊓ signedHalfSpace m 0 = τ ⊓ σ ∧
      τ ⊓ σ ∈ Δ' := by
  obtain ⟨m, hm, e⟩ := (IsFan.isRationalCone σ' hσ').isFaceOf_iff.1 (IsFan.isFaceOf_inf σ' hσ' σ hσ)
  have h1 : τ ⊓ signedHalfSpace m 0 = τ ⊓ σ := by
    rw [← inf_eq_left.2 h, inf_assoc, e, inf_assoc]
  exact ⟨m, hm, e, h1, IsFan.mem_of_isFaceOf τ hτ _
    ((IsFan.isRationalCone τ hτ).isFaceOf_iff.2 ⟨m, dualMonoid_anti h hm, h1⟩)⟩

/-! ### The fan `Δ_u` -/

/-- The intersection of two cones of $Δ_u$ is a face of the first. -/
private theorem isFaceOf_inf_cutFan [IsFan Δ] (u : M) (hσ : σ ∈ Δ) (hτ : τ ∈ Δ) (s s' : SignType) :
    (σ ⊓ signedHalfSpace u s ⊓ (τ ⊓ signedHalfSpace u s')).IsFaceOf (σ ⊓ signedHalfSpace u s) := by
  have hσr := IsFan.isRationalCone σ hσ
  obtain ⟨m, hm, e⟩ := hσr.isFaceOf_iff.1 (IsFan.isFaceOf_inf σ hσ τ hτ)
  refine (hσr.inf_signedHalfSpace u s).isFaceOf_iff.2 ?_
  obtain rfl | hs := eq_or_ne s s'
  · refine ⟨m, dualMonoid_anti inf_le_left hm, ?_⟩
    rw [inf_right_comm, e, ← inf_inf_distrib_right]
  have h0 : signedHalfSpace (K := K) u s ⊓ signedHalfSpace u s' = signedHalfSpace u 0 := by
    refine SetLike.ext fun v ↦ ⟨fun hv ↦ mem_signedHalfSpace_zero.2 (le_antisymm ?_ ?_),
      fun hv ↦ by simp [mem_signedHalfSpace, mem_signedHalfSpace_zero.1 hv]⟩
    · by_cases h : s = 1
      exacts [hv.2.2 (h ▸ hs.symm), hv.1.2 h]
    · by_cases h : s = -1
      exacts [hv.2.1 (h ▸ hs.symm), hv.1.1 h]
  have h1 (v) (hv : v ∈ σ ⊓ signedHalfSpace u s) : 0 ≤ (s : ℤ) • characterPairing K u v := by
    have := hv.2
    obtain rfl | rfl | rfl := s.trichotomy <;> simp_all
  refine ⟨m + (s : ℤ) • u, fun v hv ↦ ?_, ?_⟩
  · simpa using add_nonneg (hm v hv.1) (h1 v hv)
  · rw [inf_inf_inf_comm, ← e, h0]
    ext v
    simp only [Submodule.mem_inf, mem_signedHalfSpace_zero, map_add, map_zsmul,
      LinearMap.add_apply, LinearMap.smul_apply]
    constructor
    · rintro ⟨hv, h⟩
      have h2 := (add_eq_zero_iff_of_nonneg (hm v hv.1) (h1 v hv)).1 h
      refine ⟨⟨hv.1, h2.1⟩, ?_⟩
      have := hv.2
      obtain rfl | rfl | rfl := s.trichotomy <;> simp_all
    · rintro ⟨⟨hv, h2⟩, h3⟩
      exact ⟨⟨hv, by simp [mem_signedHalfSpace, h3]⟩, by simp [h2, h3]⟩

/-- A face of the part $σ ∩ H_u^+$ of a cone `σ` of `Δ` is an element of $Δ_u$. -/
private theorem inf_signedHalfSpace_mem_cutFan [IsFan Δ] {u m : M} (hσ : σ ∈ Δ)
    (hm : m ∈ dualMonoid (σ ⊓ signedHalfSpace u 1)) :
    σ ⊓ signedHalfSpace u 1 ⊓ signedHalfSpace m 0 ∈ cutFan Δ u := by
  have hσr := IsFan.isRationalCone σ hσ
  obtain ⟨q, p, hq, h⟩ := hσr.exists_nsmul_sub_nsmul_mem_dualMonoid hm
  have hq' : (0 : K) < q := by exact_mod_cast hq
  refine ⟨σ ⊓ signedHalfSpace (q • m - p • u) 0, IsFan.mem_of_isFaceOf σ hσ _
    (hσr.isFaceOf_iff.2 ⟨_, h, rfl⟩), if p = 0 then 1 else 0, SetLike.ext fun v ↦ ?_⟩
  have key : characterPairing K (q • m - p • u) v =
      q * characterPairing K m v - p * characterPairing K u v := by simp
  have h1 (hv : v ∈ σ) := key ▸ h v hv
  simp only [Submodule.mem_inf, mem_signedHalfSpace_zero, mem_signedHalfSpace_one, key]
  split_ifs with hp
  · simp [hp, hq'.ne', and_right_comm]
  · have hp' : (0 : K) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    simp only [mem_signedHalfSpace_zero]
    constructor
    · rintro ⟨⟨hv, h2⟩, h3⟩
      exact ⟨⟨hv, h3.ge⟩, by simpa [h3, hq'.ne'] using h2⟩
    · rintro ⟨⟨hv, h2⟩, h3⟩
      have h4 := h1 hv
      rw [h3] at h4 ⊢
      have h5 := mul_nonneg hp'.le h2
      have h6 : (p : K) * characterPairing K u v = 0 := by linarith
      exact ⟨⟨hv, by simp [h6]⟩, (mul_eq_zero.1 h6).resolve_left hp'.ne'⟩

/-- **Lemma B.3** (`lem:cd2-toric-cut`), the fan: for a fan `Δ` and an element `u` of `M`, the cones
$σ ∩ H_u^s$ with $σ ∈ Δ$ form a fan.  That it refines `Δ` is `isRefinement_cutFan`.

Source statement: "Let $\Delta$ be a fan and $u \in M$. Denote by $\Delta_u$ the set of the subsets
$\sigma \cap H_u^s$ of $N_{\mathbb{R}}$ with $\sigma \in \Delta$ and $s \in \{+,-,0\}$. Then
$\Delta_u$ is a refinement of $\Delta$."

In the source a refinement of a fan is a fan with two properties; this is the first part. -/
@[paper Lan26m "lem:cd2-toric-cut" "(fan)"]
instance isFan_cutFan (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ] (u : M) :
    IsFan (cutFan Δ u) where
  finite := ((IsFan.finite (Δ := Δ)).image2 (fun σ s ↦ σ ⊓ signedHalfSpace u s)
    (Set.finite_univ (α := SignType))).subset <| by
      rintro _ ⟨σ, hσ, s, rfl⟩
      exact ⟨σ, hσ, s, trivial, rfl⟩
  isRationalCone := by
    rintro _ ⟨σ, hσ, s, rfl⟩
    exact (IsFan.isRationalCone σ hσ).inf_signedHalfSpace u s
  isFaceOf_inf := by
    rintro _ ⟨σ, hσ, s, rfl⟩ _ ⟨τ, hτ, s', rfl⟩
    exact isFaceOf_inf_cutFan u hσ hτ s s'
  mem_of_isFaceOf := by
    rintro _ ⟨σ, hσ, s, rfl⟩ τ hτ
    obtain ⟨m, hm, rfl⟩ :=
      ((IsFan.isRationalCone σ hσ).inf_signedHalfSpace u s).isFaceOf_iff.1 hτ
    have hneg (hm : m ∈ dualMonoid (σ ⊓ signedHalfSpace u (-1))) :
        σ ⊓ signedHalfSpace u (-1) ⊓ signedHalfSpace m 0 ∈ cutFan Δ u := by
      rw [← signedHalfSpace_neg] at hm ⊢
      exact cutFan_neg Δ u ▸ inf_signedHalfSpace_mem_cutFan hσ hm
    obtain rfl | rfl | rfl := s.trichotomy
    · exact hneg hm
    · obtain ⟨s, hs, ρ, hρ, s', e⟩ : ∃ s, s ≠ 0 ∧
          σ ⊓ signedHalfSpace u s ⊓ signedHalfSpace m 0 ∈ cutFan Δ u := by
        obtain h | h := (coe_dualMonoid_inf_signedHalfSpace_zero σ u).le hm
        exacts [⟨1, by decide, inf_signedHalfSpace_mem_cutFan hσ h⟩, ⟨-1, by decide, hneg h⟩]
      have h0 (s : SignType) : signedHalfSpace (K := K) u s ⊓ signedHalfSpace u 0 =
          signedHalfSpace u 0 := inf_eq_right.2 fun v hv ↦ by
        simp [mem_signedHalfSpace, mem_signedHalfSpace_zero.1 hv]
      refine ⟨ρ, hρ, 0, ?_⟩
      conv_lhs => rw [← h0 s', ← inf_assoc, e, inf_right_comm, inf_assoc σ, h0 s]
    · exact inf_signedHalfSpace_mem_cutFan hσ hm

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.3** (`lem:cd2-toric-cut`): for a fan `Δ` and an element `u` of `M`, the set $Δ_u$ of
the cones $σ ∩ H_u^s$ with $σ ∈ Δ$ is a refinement of `Δ`.

Source statement: "Let $\Delta$ be a fan and $u \in M$. Denote by $\Delta_u$ the set of the subsets
$\sigma \cap H_u^s$ of $N_{\mathbb{R}}$ with $\sigma \in \Delta$ and $s \in \{+,-,0\}$. Then
$\Delta_u$ is a refinement of $\Delta$."

In the source a refinement is a fan; that part is `isFan_cutFan`. -/
@[paper Lan26m "lem:cd2-toric-cut" "(refinement)"]
theorem isRefinement_cutFan (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) (u : M) :
    IsRefinement (cutFan Δ u) Δ where
  exists_le := by
    rintro _ ⟨σ, hσ, s, rfl⟩
    exact ⟨σ, hσ, inf_le_left⟩
  iUnion_eq := by
    ext v
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    constructor
    · rintro ⟨_, ⟨σ, hσ, s, rfl⟩, hv⟩
      exact ⟨σ, hσ, hv.1⟩
    · rintro ⟨σ, hσ, hv⟩
      obtain h | h := le_total 0 (characterPairing K u v)
      · exact ⟨_, ⟨σ, hσ, 1, rfl⟩, hv, by simpa using h⟩
      · exact ⟨_, ⟨σ, hσ, -1, rfl⟩, hv, by simpa using h⟩

/-! ### A common sequence of cuts -/

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The cones of the set obtained from `Δ` by cutting with the elements of a list without
repetitions are the intersections of a cone of `Δ` with one of the sets $H_u^s$ for every `u` in the
list. -/
theorem mem_foldl_cutFan {l : List M} (hl : l.Nodup) : τ ∈ l.foldl cutFan Δ ↔
    ∃ σ ∈ Δ, ∃ s : M → SignType, ∀ v, v ∈ τ ↔ v ∈ σ ∧ ∀ u ∈ l, v ∈ signedHalfSpace u (s u) := by
  classical
  induction l using List.reverseRecOn generalizing τ with
  | nil => simpa using ⟨fun h ↦ ⟨τ, h, fun _ ↦ .rfl⟩, fun ⟨σ, hσ, h⟩ ↦ SetLike.ext h ▸ hσ⟩
  | append_singleton l a ih =>
    have hl' : a ∉ l := by
      have := List.nodup_append.1 hl
      exact fun h ↦ this.2.2 a h a (List.mem_singleton_self a) rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_cutFan]
    constructor
    · rintro ⟨ρ, hρ, s, rfl⟩
      obtain ⟨σ, hσ, s', h⟩ := (ih (List.nodup_append.1 hl).1).1 hρ
      refine ⟨σ, hσ, Function.update s' a s, fun v ↦ ?_⟩
      have h1 : (∀ u ∈ l, v ∈ signedHalfSpace u (Function.update s' a s u)) ↔
          ∀ u ∈ l, v ∈ signedHalfSpace u (s' u) := forall₂_congr fun u hu ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hl')]
      simp [Submodule.mem_inf, h, or_imp, forall_and, h1, and_assoc]
    · rintro ⟨σ, hσ, s, h⟩
      refine ⟨σ ⊓ ⨅ u ∈ l, signedHalfSpace u (s u),
        (ih (List.nodup_append.1 hl).1).2 ⟨σ, hσ, s, fun v ↦ by simp [Submodule.mem_iInf]⟩, s a,
        SetLike.ext fun v ↦ ?_⟩
      simp [Submodule.mem_iInf, h, or_imp, forall_and, and_assoc]

/-- Every element of a cone `σ` of `Δ` lies in a cone of the refinement `Δ'` that is contained in
`σ`. -/
theorem IsRefinement.exists_mem_le [IsFan Δ] [IsFan Δ'] (h : IsRefinement Δ' Δ) (hσ : σ ∈ Δ)
    {v : K ⊗[ℤ] Module.Dual ℤ M} (hv : v ∈ σ) : ∃ τ ∈ Δ', τ ≤ σ ∧ v ∈ τ := by
  have h1 : v ∈ ⋃ τ ∈ Δ', (τ : Set (K ⊗[ℤ] Module.Dual ℤ M)) :=
    h.iUnion_eq ▸ Set.mem_iUnion₂.2 ⟨σ, hσ, hv⟩
  obtain ⟨τ, hτ, hvτ⟩ := Set.mem_iUnion₂.1 h1
  obtain ⟨σ', hσ', hle⟩ := h.exists_le τ hτ
  obtain ⟨-, -, -, -, h2⟩ := IsFan.exists_inf_signedHalfSpace_eq hτ hσ hσ' hle
  exact ⟨τ ⊓ σ, h2, inf_le_right, hvτ, hv⟩

/-- The parts of a cone `σ` of `Δ` cut out by elements of `M` that define all cones of the
refinement `Δ'` are contained in cones of `Δ'` that are contained in `σ`. -/
private theorem IsRefinement.exists_ge [IsFan Δ] [IsFan Δ'] (h : IsRefinement Δ' Δ) (hσ : σ ∈ Δ)
    {a : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M) → Finset M}
    (ha : ∀ τ ∈ Δ', ∀ v, v ∈ τ ↔ ∀ m ∈ a τ, 0 ≤ characterPairing K m v) {l : List M}
    (hl : ∀ τ ∈ Δ', ∀ m ∈ a τ, m ∈ l) {s : M → SignType}
    {ρ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
    (hρ : ∀ v, v ∈ ρ ↔ v ∈ σ ∧ ∀ u ∈ l, v ∈ signedHalfSpace u (s u)) :
    ∃ τ ∈ Δ', τ ≤ σ ∧ ρ ≤ τ := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 (τ) : ∃ m : M, τ ∈ Δ' → τ ≤ σ → m ∈ l ∧ (∃ v ∈ ρ, characterPairing K m v < 0) ∧
      ∀ v ∈ ρ, v ∈ τ → characterPairing K m v = 0 := by
    by_cases hτ : τ ∈ Δ' ∧ τ ≤ σ
    · obtain ⟨v, hv, hvτ⟩ := IsConcreteLE.not_le_iff_exists.1 (hcon τ hτ.1 hτ.2)
      rw [ha τ hτ.1] at hvτ
      push Not at hvτ
      obtain ⟨m, hm, hmv⟩ := hvτ
      have hml := hl τ hτ.1 m hm
      have hs : s m = -1 := by
        by_contra hs
        exact hmv.not_ge ((((hρ v).1 hv).2 m hml).1 hs)
      refine ⟨m, fun _ _ ↦ ⟨hml, ⟨v, hv, hmv⟩, fun w hw hwτ ↦
        le_antisymm ?_ ((ha τ hτ.1 w).1 hwτ m hm)⟩⟩
      simpa [hs] using ((hρ w).1 hw).2 m hml
    · exact ⟨0, fun h h' ↦ absurd ⟨h, h'⟩ hτ⟩
  choose m hm using h1
  have h2 : ∀ v ∈ ρ, ∃ τ ∈ (IsFan.finite (Δ := Δ')).toFinset.filter (· ≤ σ),
      v ∈ LinearMap.ker (characterPairing K (m τ)) := fun v hv ↦ by
    obtain ⟨τ, hτ, hle, hvτ⟩ := h.exists_mem_le hσ ((hρ v).1 hv).1
    exact ⟨τ, Finset.mem_filter.2 ⟨by simpa using hτ, hle⟩, (hm τ hτ hle).2.2 v hv hvτ⟩
  obtain ⟨τ, hτ, h3⟩ := ρ.exists_forall_mem_of_forall_exists_mem h2
  obtain ⟨hτ, hle⟩ := Finset.mem_filter.1 hτ
  obtain ⟨-, ⟨v, hv, h4⟩, -⟩ := hm τ (by simpa using hτ) hle
  exact h4.ne (h3 v hv)

/-- **Lemma B.4** (`lem:cd2-toric-refinement`): let `Δ'` be a refinement of a fan `Δ`.  Then there
are finitely many elements $u_1, …, u_r$ of `M`, with $r ≥ 1$, such that cutting `Δ` and `Δ'` with
them one after the other gives the same fan.

Source statement: "Let $\Delta^\prime$ be a refinement of a fan $\Delta$. For $u_1,\ldots,u_r \in
M$, define $\Delta_{u_1,\ldots,u_r} := (\Delta_{u_1,\ldots,u_{r-1}})_{u_r}$ and
$\Delta^\prime_{u_1,\ldots,u_r} := (\Delta^\prime_{u_1,\ldots,u_{r-1}})_{u_r}$ inductively. Then
there exist an integer $r \geq 1$ and elements $u_1,\ldots,u_r \in M$ with
$\Delta_{u_1,\ldots,u_r} = \Delta^\prime_{u_1,\ldots,u_r}$." -/
@[paper Lan26m "lem:cd2-toric-refinement"]
theorem IsRefinement.exists_foldl_cutFan_eq [IsFan Δ] [IsFan Δ'] (h : IsRefinement Δ' Δ) :
    ∃ l : List M, l ≠ [] ∧ l.foldl cutFan Δ = l.foldl cutFan Δ' := by
  classical
  have h1 (τ) : ∃ a : Finset M, τ ∈ Δ' → ∀ v, v ∈ τ ↔ ∀ m ∈ a, 0 ≤ characterPairing K m v := by
    by_cases hτ : τ ∈ Δ'
    · obtain ⟨-, a, ha⟩ := isRationalCone_iff.1 (IsFan.isRationalCone τ hτ)
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨∅, fun h ↦ absurd h hτ⟩
  choose a ha using h1
  let A := insert 0 ((IsFan.finite (Δ := Δ')).toFinset.biUnion a)
  have hA (τ) (hτ : τ ∈ Δ') (m) (hm : m ∈ a τ) : m ∈ A.toList := Finset.mem_toList.2
    (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨τ, by simpa using hτ, hm⟩))
  refine ⟨A.toList, List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_insert_self _ _)),
    Set.Subset.antisymm (fun ρ hρ ↦ ?_) fun ρ hρ ↦ ?_⟩
  · obtain ⟨σ, hσ, s, hs⟩ := (mem_foldl_cutFan A.nodup_toList).1 hρ
    obtain ⟨τ, hτ, hle, hρτ⟩ := h.exists_ge hσ ha hA hs
    exact (mem_foldl_cutFan A.nodup_toList).2 ⟨τ, hτ, s, fun v ↦
      ⟨fun hv ↦ ⟨hρτ hv, ((hs v).1 hv).2⟩, fun hv ↦ (hs v).2 ⟨hle hv.1, hv.2⟩⟩⟩
  · obtain ⟨τ, hτ, s, hs⟩ := (mem_foldl_cutFan A.nodup_toList).1 hρ
    obtain ⟨σ, hσ, hle⟩ := h.exists_le τ hτ
    refine (mem_foldl_cutFan A.nodup_toList).2 ⟨σ, hσ, fun u ↦ if u ∈ a τ ∧ s u ≠ 1 then 0 else s u,
      fun v ↦ (hs v).trans ⟨fun ⟨hv, hv'⟩ ↦ ⟨hle hv, fun u hu ↦ ?_⟩, fun ⟨hv, hv'⟩ ↦
        ⟨(ha τ hτ v).2 fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩⟩
    · dsimp only
      split_ifs with h2
      · exact mem_signedHalfSpace_zero.2
          (le_antisymm ((hv' u hu).2 h2.2) ((ha τ hτ v).1 hv u h2.1))
      · exact hv' u hu
    · have h3 := hv' u (hA τ hτ u hu)
      by_cases h2 : s u = 1
      · simpa [h2] using h3
      · simp only [hu, h2, ne_eq, not_false_eq_true, and_self, ite_true,
          mem_signedHalfSpace_zero] at h3
        exact h3.ge
    · have h3 := hv' u hu
      dsimp only at h3
      split_ifs at h3 with h2
      · simp [mem_signedHalfSpace, mem_signedHalfSpace_zero.1 h3]
      · exact h3

end FourierMukai.Toric
