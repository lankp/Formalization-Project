/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.MonoidAlgebra.Localization
public import FourierMukai.ForMathlib.Geometry.Convex.Cone.DoubleDescription
public import FourierMukai.ForMathlib.Geometry.Convex.Cone.ExposedFace
public import FourierMukai.Toric.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Rational cones and their monoids

For a lattice `M`, a rational cone `σ` of $K ⊗ \mathrm{Hom}(M, ℤ)$ has two descriptions, by
generators and by inequalities, and its faces are cut out by the elements of the monoid $S_σ$.  This
monoid is finitely generated, and the monoids of the three parts into which an element `u` of `M`
cuts the cone are computed from it.

## Main results

* `FourierMukai.Toric.isRationalCone_iff`: rational cones are the finite intersections of
  half-spaces of elements of `M` that contain no line.
* `FourierMukai.Toric.IsRationalCone.fg_dualMonoid`: the monoid $S_σ$ is finitely generated.
* `FourierMukai.Toric.IsRationalCone.isFaceOf_iff`: the faces of `σ` are the $σ ∩ H_m^0$ with
  $m ∈ S_σ$.
* `FourierMukai.Toric.IsRationalCone.mem_dualMonoid_inf_iff`, `isLocalization_away_dualMonoid`,
  `exists_nsmul_sub_nsmul_mem_dualMonoid`, `coe_dualMonoid_inf_signedHalfSpace_zero`,
  `dualMonoid_eq_inf`: the monoids of the parts of a cone, [Lan26m, Lemma B.2].
* `FourierMukai.Toric.IsRationalCone.dualMonoid_inf`: $S_{σ ∩ τ} = S_σ + S_τ$ if $σ ∩ τ$ is a face
  of both cones.

## References

* [Lan26m] P. Lank, Reminder B.1 and Lemma B.2.

## Tags

rational cone, face, Gordan's lemma, Farkas' lemma
-/

@[expose] public section

open PointedCone
open scoped TensorProduct

namespace FourierMukai.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {M : Type*} [AddCommGroup M]

/-- The lattice point `w` of $\mathrm{Hom}(M, ℤ)$ in $K ⊗ \mathrm{Hom}(M, ℤ)$. -/
local notation "ι" => fun w : Module.Dual ℤ M ↦ (1 : K) ⊗ₜ[ℤ] w

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem one_tmul_zsmul (n : ℤ) (w : Module.Dual ℤ M) :
    (1 : K) ⊗ₜ[ℤ] (n • w) = (n : K) • (1 : K) ⊗ₜ[ℤ] w := by
  rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

private theorem nonneg_of_mem_hull {t : Set (Module.Dual ℤ M)} {m : M} (h : ∀ w ∈ t, 0 ≤ w m)
    {v : K ⊗[ℤ] Module.Dual ℤ M} (hv : v ∈ hull K (ι '' t)) : 0 ≤ characterPairing K m v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    simpa using h w hw
  | zero => simp
  | add x y _ _ hx hy => simpa using add_nonneg hx hy
  | smul a x _ hx =>
    exact (map_smul (characterPairing K m) (a : K) x).ge.trans' (mul_nonneg a.2 hx)

/-- A rational cone `σ` contains finitely many lattice points such that an element of `M` lies in
$S_σ$ exactly when it is nonnegative at them. -/
theorem IsRationalCone.exists_finset_mem_dualMonoid_iff
    {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hσ : IsRationalCone σ) :
    ∃ t : Finset (Module.Dual ℤ M), (∀ w ∈ t, (1 : K) ⊗ₜ[ℤ] w ∈ σ) ∧
      ∀ m : M, m ∈ dualMonoid σ ↔ ∀ w ∈ t, 0 ≤ w m := by
  obtain ⟨t, rfl⟩ := hσ.exists_hull_eq
  have h (w) (hw : w ∈ t) : (1 : K) ⊗ₜ[ℤ] w ∈ hull K (ι '' (t : Set (Module.Dual ℤ M))) :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  exact ⟨t, h, fun m ↦ ⟨fun hm w hw ↦ by simpa using hm _ (h w hw),
    fun hm v hv ↦ nonneg_of_mem_hull hm hv⟩⟩

/-! ### The two descriptions of a rational cone -/

section Descriptions

private theorem smul_mem_hull {t : Set (Module.Dual ℤ M)} {w : Module.Dual ℤ M} {n : ℕ}
    (hn : 0 < n) (h : n • w ∈ AddSubmonoid.closure t) :
    (1 : K) ⊗ₜ[ℤ] w ∈ hull K (ι '' t) := by
  have key {x : Module.Dual ℤ M} (hx : x ∈ AddSubmonoid.closure t) :
      (1 : K) ⊗ₜ[ℤ] x ∈ hull K (ι '' t) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (1 : K) ⊗ₜ[ℤ] w = (n : K)⁻¹ • (1 : K) ⊗ₜ[ℤ] (n • w) := by
    rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn']
  rw [h1]
  exact smul_mem _ (by positivity) (key h)

variable [Module.Free ℤ M] [Module.Finite ℤ M]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Two elements of $K ⊗ \mathrm{Hom}(M, ℤ)$ with the same pairing with every element of `M` are
equal. -/
@[ext]
theorem ext_characterPairing {v w : K ⊗[ℤ] Module.Dual ℤ M}
    (h : ∀ m : M, characterPairing K m v = characterPairing K m w) : v = w := by
  let b := Module.Free.chooseBasis ℤ M
  refine (b.dualBasis.baseChange K).ext_elem fun i ↦ ?_
  have h1 : (b.dualBasis.baseChange K).coord i = characterPairing K (b i) := by
    refine (b.dualBasis.baseChange K).ext fun j ↦ ?_
    simp [Finsupp.single_apply]
  simpa only [← h1, Module.Basis.coord_apply] using h (b i)

variable (K) in
private theorem exists_finset_hull_eq_top :
    ∃ t : Finset (Module.Dual ℤ M), hull K (ι '' (t : Set (Module.Dual ℤ M))) = ⊤ := by
  classical
  let b := (Module.Free.chooseBasis ℤ M).dualBasis
  refine ⟨Finset.univ.image b ∪ Finset.univ.image fun i ↦ -b i, top_le_iff.1 fun v _ ↦ ?_⟩
  set C := hull K (ι '' ((Finset.univ.image b ∪ Finset.univ.image fun i ↦ -b i :
    Finset (Module.Dual ℤ M)) : Set (Module.Dual ℤ M)))
  have h1 (i) (a : K) : a • (1 : K) ⊗ₜ[ℤ] b i ∈ C := by
    obtain ha | ha := le_total 0 a
    · exact smul_mem _ ha (Submodule.subset_span ⟨b i, by simp, rfl⟩)
    · have h2 : a • (1 : K) ⊗ₜ[ℤ] b i = -a • (1 : K) ⊗ₜ[ℤ] (-b i) := by
        rw [TensorProduct.tmul_neg, smul_neg, neg_smul, neg_neg]
      rw [h2]
      exact smul_mem _ (neg_nonneg.2 ha) (Submodule.subset_span ⟨-b i, by simp, rfl⟩)
  rw [← (b.baseChange K).sum_repr v]
  exact sum_mem fun i _ ↦ by simpa using h1 i ((b.baseChange K).repr v i)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem exists_finset_image_eq_halfSpaceGenerators (m : M)
    (t : Finset (Module.Dual ℤ M)) : ∃ t' : Finset (Module.Dual ℤ M),
      ι '' (t' : Set (Module.Dual ℤ M)) =
        halfSpaceGenerators (characterPairing K m) (ι '' (t : Set (Module.Dual ℤ M))) := by
  classical
  refine ⟨t.filter (0 ≤ · m) ∪ ((t ×ˢ t).filter fun p ↦ 0 < p.1 m ∧ p.2 m < 0).image fun p ↦
    p.1 m • p.2 - p.2 m • p.1, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [Finset.coe_union, Finset.coe_filter, Finset.coe_image, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_image, Finset.mem_product, Prod.exists] at hw
    obtain ⟨hw, h⟩ | ⟨g, h, ⟨⟨hg, hh⟩, h1, h2⟩, rfl⟩ := hw
    · exact .inl ⟨⟨w, hw, rfl⟩, by simpa using h⟩
    · refine .inr ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, by simpa using h1, by simpa using h2, ?_⟩
      simp only [TensorProduct.tmul_sub, one_tmul_zsmul, characterPairing_tmul, zsmul_one]
  · rintro (⟨⟨w, hw, rfl⟩, h⟩ | ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, h2, rfl⟩)
    · exact ⟨w, Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨hw, by simpa using h⟩)), rfl⟩
    · refine ⟨g m • h - h m • g, ?_, by
        simp only [TensorProduct.tmul_sub, one_tmul_zsmul, characterPairing_tmul, zsmul_one]⟩
      refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(g, h), ?_, rfl⟩))
      exact Finset.mem_filter.2 ⟨Finset.mk_mem_product hg hh, by simpa using h1,
        by simpa using h2⟩

variable (K) in
/-- A cone of $K ⊗ \mathrm{Hom}(M, ℤ)$ defined by finitely many inequalities with coefficients in
the lattice `M` is generated by finitely many lattice points. -/
theorem exists_finset_mem_hull_iff_forall_nonneg (s : Finset M) :
    ∃ t : Finset (Module.Dual ℤ M), ∀ v : K ⊗[ℤ] Module.Dual ℤ M,
      v ∈ hull K (ι '' (t : Set (Module.Dual ℤ M))) ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨t, ht⟩ := exists_finset_hull_eq_top K (M := M)
    exact ⟨t, fun v ↦ by simp [ht]⟩
  | insert m s _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := exists_finset_image_eq_halfSpaceGenerators (K := K) m t
    refine ⟨t', fun v ↦ ?_⟩
    rw [ht', ← mem_hull_and_nonneg_iff, ht v, Finset.forall_mem_insert, and_comm]

variable (K) in
/-- A cone of $K ⊗ \mathrm{Hom}(M, ℤ)$ generated by finitely many lattice points is defined by
finitely many inequalities with coefficients in the lattice `M`. -/
theorem exists_finset_mem_hull_iff_forall_nonneg' (t : Finset (Module.Dual ℤ M)) :
    ∃ s : Finset M, ∀ v : K ⊗[ℤ] Module.Dual ℤ M,
      v ∈ hull K (ι '' (t : Set (Module.Dual ℤ M))) ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v := by
  classical
  obtain ⟨s', hs'⟩ := AddSubmonoid.exists_finset_dual_forall_nonneg_iff t
  let e := Module.evalEquiv ℤ M
  have he (φ : Module.Dual ℤ (Module.Dual ℤ M)) (w : Module.Dual ℤ M) : w (e.symm φ) = φ w := by
    simp [e]
  refine ⟨s'.image e.symm, fun v ↦ ⟨fun hv m hm ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hm
    refine nonneg_of_mem_hull (fun w hw ↦ ?_) hv
    rw [he]
    exact (hs' w).2 ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure hw⟩ φ hφ
  · obtain ⟨t', ht'⟩ := exists_finset_mem_hull_iff_forall_nonneg K (s'.image e.symm)
    refine (Submodule.span_le (p := hull K (ι '' (t : Set (Module.Dual ℤ M))))).2 ?_ ((ht' v).2 h)
    rintro _ ⟨w, hw, rfl⟩
    have h1 := (ht' (1 ⊗ₜ w)).1 (Submodule.subset_span ⟨w, hw, rfl⟩)
    obtain ⟨n, hn, h2⟩ := (hs' w).1 fun φ hφ ↦ by
      simpa [he] using h1 (e.symm φ) (Finset.mem_image_of_mem _ hφ)
    exact smul_mem_hull hn h2

/-- **Reminder B.1** (`remind:cd2-toric`), the second description of cones: a cone is rational if
and only if it contains no line and is the intersection of finitely many half-spaces $H_m^+$ with
$m ∈ M$.

Source statement: "Equivalently, $\sigma$ contains no line and is the intersection of finitely many
sets $H_u^+$ with $u \in M$." -/
@[paper Lan26m "remind:cd2-toric" "(second description)"]
theorem isRationalCone_iff {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} :
    IsRationalCone σ ↔ (σ : ConvexCone K (K ⊗[ℤ] Module.Dual ℤ M)).Salient ∧
      ∃ s : Finset M, ∀ v, v ∈ σ ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    exact ⟨h, exists_finset_mem_hull_iff_forall_nonneg' K t⟩
  · rintro ⟨h, s, hs⟩
    obtain ⟨t, ht⟩ := exists_finset_mem_hull_iff_forall_nonneg K s
    exact ⟨⟨t, SetLike.ext fun v ↦ (ht v).trans (hs v).symm⟩, h⟩

end Descriptions

/-! ### Faces, and the parts of a cone -/

section Faces

variable [Module.Free ℤ M] [Module.Finite ℤ M] {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- The parts $σ ∩ H_u^s$ of a rational cone `σ` are rational cones. -/
theorem IsRationalCone.inf_signedHalfSpace (hσ : IsRationalCone σ) (u : M) (s : SignType) :
    IsRationalCone (σ ⊓ signedHalfSpace u s) := by
  classical
  obtain ⟨h, a, ha⟩ := isRationalCone_iff.1 hσ
  refine isRationalCone_iff.2 ⟨h.anti fun _ hv ↦ hv.1, ?_⟩
  obtain rfl | rfl | rfl := s.trichotomy
  · exact ⟨insert (-u) a, fun v ↦ by simp [ha, and_comm]⟩
  · exact ⟨insert u (insert (-u) a), fun v ↦ by simp [ha, and_comm, le_antisymm_iff, and_assoc]⟩
  · exact ⟨insert u a, fun v ↦ by simp [ha, and_comm]⟩

/-- **Reminder B.1** (`remind:cd2-toric`), faces: the faces of a rational cone `σ`, in the sense of
Mathlib's `PointedCone.IsFaceOf`, are the sets $σ ∩ H_m^0$ with $m ∈ S_σ$.

Source statement: "A face of $\sigma$ is a subset $\sigma \cap H_m^0$ with $m \in S_\sigma$." -/
@[paper Lan26m "remind:cd2-toric" "(face)"]
theorem IsRationalCone.isFaceOf_iff (hσ : IsRationalCone σ) :
    τ.IsFaceOf σ ↔ ∃ m ∈ dualMonoid σ, σ ⊓ signedHalfSpace m 0 = τ := by
  constructor
  · intro h
    obtain ⟨-, s, hs⟩ := isRationalCone_iff.1 hσ
    obtain ⟨t, hts, ht⟩ := h.exists_subset_forall_mem_iff (f := characterPairing K) hs
    refine ⟨∑ i ∈ t, i, sum_mem fun i hi v hv ↦ (hs v).1 hv i (hts hi), SetLike.ext fun v ↦ ?_⟩
    rw [ht v, Submodule.mem_inf, mem_signedHalfSpace_zero, map_sum]
  · rintro ⟨m, hm, rfl⟩
    exact .of_forall_mem_iff (characterPairing K m) hm fun v ↦ by simp

/-- **Reminder B.1** (`remind:cd2-toric`), faces of cones: a face of a rational cone is a rational
cone.

Source statement: "Faces of cones are cones." -/
@[paper Lan26m "remind:cd2-toric" "(faces are cones)"]
theorem IsRationalCone.of_isFaceOf (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) :
    IsRationalCone τ := by
  obtain ⟨m, -, rfl⟩ := hσ.isFaceOf_iff.1 h
  exact hσ.inf_signedHalfSpace m 0

omit [Module.Free ℤ M] in
/-- **Reminder B.1** (`remind:cd2-toric`), the monoid of a cone (Gordan's lemma): the monoid $S_σ$
of a rational cone `σ` is finitely generated.

Source statement: "The elements $m \in M$ with $\sigma \subseteq H_m^+$ form a finitely generated
monoid $S_\sigma$." -/
@[paper Lan26m "remind:cd2-toric" "(monoid)"]
theorem IsRationalCone.fg_dualMonoid (hσ : IsRationalCone σ) : (dualMonoid σ).FG := by
  obtain ⟨t, -, ht⟩ := hσ.exists_finset_mem_dualMonoid_iff
  have : Module.Finite ℕ M := Module.Finite.iff_addMonoid_fg.2
    (AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›))
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' ℕ M
  let f : (t → ℕ) × (Fin n → ℕ) →+ (t → ℤ) :=
    (AddMonoidHom.mk' (fun m w ↦ w.1 m) (by intros; ext; simp)).comp
      (p.toAddMonoidHom.comp (AddMonoidHom.snd _ _))
  let g : (t → ℕ) × (Fin n → ℕ) →+ (t → ℤ) :=
    ((Nat.castAddMonoidHom ℤ).compLeft t).comp (AddMonoidHom.fst _ _)
  have h : dualMonoid σ = (f.eqLocusM g).map (p.toAddMonoidHom.comp (AddMonoidHom.snd _ _)) := by
    ext m
    simp only [ht, AddSubmonoid.mem_map, AddMonoidHom.mem_eqLocusM, Prod.exists]
    constructor
    · intro hm
      obtain ⟨a, rfl⟩ := hp m
      exact ⟨fun w ↦ (w.1 (p a)).toNat, a, by ext w; simp [f, g, hm w.1 w.2], rfl⟩
    · rintro ⟨v, a, h, rfl⟩ w hw
      have h : w (p a) = v ⟨w, hw⟩ := congrFun h ⟨w, hw⟩
      simp [h]
  rw [h]
  exact (AddSubmonoid.fg_eqLocusM f g).map _

end Faces

/-! ### Cones of a fan -/

section Fan

variable {Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ]
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- The intersection of two cones of a fan is a cone of the fan. -/
theorem IsFan.inf_mem (hσ : σ ∈ Δ) (hτ : τ ∈ Δ) : σ ⊓ τ ∈ Δ :=
  IsFan.mem_of_isFaceOf σ hσ _ (IsFan.isFaceOf_inf σ hσ τ hτ)

/-- A cone of a fan that is contained in another cone of the fan is a face of it. -/
theorem IsFan.isFaceOf_of_le (hτ : τ ∈ Δ) (hσ : σ ∈ Δ) (h : τ ≤ σ) : τ.IsFaceOf σ :=
  inf_eq_right.2 h ▸ IsFan.isFaceOf_inf σ hσ τ hτ

/-- The faces of a rational cone form a fan. -/
theorem IsRationalCone.isFan_setOf_isFaceOf [Module.Free ℤ M] [Module.Finite ℤ M]
    (hσ : IsRationalCone σ) : IsFan {τ | τ.IsFaceOf σ} where
  finite := by
    obtain ⟨-, s, hs⟩ := isRationalCone_iff.1 hσ
    exact IsFaceOf.finite_setOf hs
  isRationalCone _ hτ := hσ.of_isFaceOf hτ
  mem_of_isFaceOf _ hτ _ h := h.trans hτ
  isFaceOf_inf _ hτ _ hτ' := (IsFaceOf.isFaceOf_iff_le (hτ.inf_left hτ') hτ).2 inf_le_left

end Fan

/-! ### The monoids of the parts of a cone -/

section Parts

variable {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} {u : M}

/-- **Lemma B.2 (1)** (`lem:cd2-toric-cones-face`), the monoid: if $u ∈ S_σ$, then
$S_{σ ∩ H_u^0}$ consists of the elements $m - p u$ with $m ∈ S_σ$ and `p` a natural number.

Source statement: "If $u \in S_\sigma$, then $S_{\sigma \cap H_u^0}$ consists of the elements
$m - pu$ with $m \in S_\sigma$ and $p \geq 0$ an integer." -/
@[paper Lan26m "lem:cd2-toric-cones-face" "(monoid)"]
theorem IsRationalCone.mem_dualMonoid_inf_iff (hσ : IsRationalCone σ) (hu : u ∈ dualMonoid σ)
    {n : M} : n ∈ dualMonoid (σ ⊓ signedHalfSpace u 0) ↔
      ∃ m ∈ dualMonoid σ, ∃ p : ℕ, m - p • u = n := by
  constructor
  · intro hn
    obtain ⟨t, htσ, ht⟩ := hσ.exists_finset_mem_dualMonoid_iff
    refine ⟨n + (∑ w ∈ t, (w n).natAbs) • u, (ht _).2 fun w hw ↦ ?_, _, add_sub_cancel_right _ _⟩
    have h1 : ((w n).natAbs : ℤ) ≤ (∑ w ∈ t, (w n).natAbs : ℕ) := by
      exact_mod_cast Finset.single_le_sum (f := fun w ↦ (w n).natAbs) (fun _ _ ↦ zero_le) hw
    rw [map_add, map_nsmul, nsmul_eq_mul]
    obtain h | h := ((ht u).1 hu w hw).eq_or_lt
    · have h2 := hn (1 ⊗ₜ w) ⟨htσ w hw, by simp [← h]⟩
      simpa [← h] using h2
    · have h3 := le_mul_of_one_le_right (a := ((∑ w ∈ t, (w n).natAbs : ℕ) : ℤ)) (by positivity)
        (Int.add_one_le_iff.2 h)
      have h4 := neg_abs_le (w n)
      rw [Int.abs_eq_natAbs] at h4
      linarith
  · rintro ⟨m, hm, p, rfl⟩ v ⟨hv, hv0⟩
    simpa [mem_signedHalfSpace_zero.1 hv0] using hm v hv

/-- **Lemma B.2 (1)** (`lem:cd2-toric-cones-face`), the localization: if $u ∈ S_σ$, then
$R[S_{σ ∩ H_u^0}]$ is the localization of $R[S_σ]$ at the monomial of `u`, for every commutative
ring `R`.  The form with open subschemes is `IsRationalCone.opensRange_affineToricMap`. -/
theorem IsRationalCone.isLocalization_away_dualMonoid (hσ : IsRationalCone σ)
    (hu : u ∈ dualMonoid σ) (R : Type*) [CommRing R] :
    letI := (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion
      (dualMonoid_anti (inf_le_left : σ ⊓ signedHalfSpace u 0 ≤ σ)))).toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single (⟨u, hu⟩ : dualMonoid σ) (1 : R))
      (AddMonoidAlgebra R (dualMonoid (σ ⊓ signedHalfSpace u 0))) := by
  have hv : -u ∈ dualMonoid (σ ⊓ signedHalfSpace u 0) :=
    (hσ.mem_dualMonoid_inf_iff hu).2 ⟨0, zero_mem _, 1, by simp⟩
  refine AddMonoidAlgebra.isLocalization_away_mapDomainRingHom R
    (AddSubmonoid.inclusion_injective _) (v := ⟨-u, hv⟩) (Subtype.ext (add_neg_cancel u)) ?_
  rintro ⟨n, hn⟩
  obtain ⟨m, hm, p, rfl⟩ := (hσ.mem_dualMonoid_inf_iff hu).1 hn
  exact ⟨p, ⟨m, hm⟩, Subtype.ext (by simp)⟩

/-- **Lemma B.2 (2)** (`lem:cd2-toric-cones-integral`): for $m ∈ S_{σ ∩ H_u^+}$ there are natural
numbers $q ≥ 1$ and `p` with $q m - p u ∈ S_σ$.

Source statement: "For every $m \in S_{\sigma \cap H_u^+}$, there exist integers $q \geq 1$ and
$p \geq 0$ with $qm - pu \in S_\sigma$." -/
@[paper Lan26m "lem:cd2-toric-cones-integral"]
theorem IsRationalCone.exists_nsmul_sub_nsmul_mem_dualMonoid (hσ : IsRationalCone σ) {m : M}
    (hm : m ∈ dualMonoid (σ ⊓ signedHalfSpace u 1)) :
    ∃ q p : ℕ, 1 ≤ q ∧ q • m - p • u ∈ dualMonoid σ := by
  classical
  obtain ⟨t, htσ, ht⟩ := hσ.exists_finset_mem_dualMonoid_iff
  have hpos (w) (hw : w ∈ t) (h : 0 ≤ w u) : 0 ≤ w m := by
    simpa using hm (1 ⊗ₜ w) ⟨htσ w hw, by simpa using h⟩
  have hcross (v w) (hv : v ∈ t) (hw : w ∈ t) (h1 : 0 < v u) (h2 : w u < 0) :
      0 ≤ v u * w m - w u * v m := by
    have h : (1 : K) ⊗ₜ[ℤ] (v u • w - w u • v) ∈ σ ⊓ signedHalfSpace u 1 := by
      refine ⟨?_, by simp [mul_comm]⟩
      rw [sub_eq_add_neg, ← neg_smul, TensorProduct.tmul_add, one_tmul_zsmul, one_tmul_zsmul]
      exact add_mem (smul_mem _ (by exact_mod_cast h1.le) (htσ w hw))
        (smul_mem _ (by exact_mod_cast (neg_pos.2 h2).le) (htσ v hv))
    have h3 := hm _ h
    rw [characterPairing_tmul, zsmul_one] at h3
    simpa using (by exact_mod_cast h3 : 0 ≤ (v u • w - w u • v) m)
  let T : Finset ℚ := insert 0 ((t.filter (· u < 0)).image fun w ↦ (w m : ℚ) / w u)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  set r := T.max' hT with hr
  have hr0 : 0 ≤ r := T.le_max' _ (Finset.mem_insert_self _ _)
  have hneg (w) (hw : w ∈ t) (h : w u < 0) : (w m : ℚ) / w u ≤ r :=
    T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, h⟩)))
  have hle (w) (hw : w ∈ t) (h : 0 < w u) : r ≤ (w m : ℚ) / w u := by
    have hwu : (0 : ℚ) < w u := by exact_mod_cast h
    obtain h1 | h1 := Finset.mem_insert.1 (T.max'_mem hT)
    · rw [hr, h1]
      exact div_nonneg (by exact_mod_cast hpos w hw h.le) hwu.le
    · obtain ⟨w', hw', h2⟩ := Finset.mem_image.1 h1
      obtain ⟨hw', h3⟩ := Finset.mem_filter.1 hw'
      rw [hr, ← h2, div_le_iff_of_neg (by exact_mod_cast h3), div_mul_eq_mul_div,
        div_le_iff₀ hwu]
      have h4 := hcross w w' hw hw' h h3
      have h5 : w m * w' u ≤ w' m * w u := by linarith
      exact_mod_cast h5
  have key (w) (hw : w ∈ t) : 0 ≤ (w m : ℚ) - r * w u := by
    obtain h | h | h := lt_trichotomy (w u) 0
    · have := (div_le_iff_of_neg (by exact_mod_cast h)).1 (hneg w hw h)
      linarith
    · simpa [h] using hpos w hw h.ge
    · have := (le_div_iff₀ (by exact_mod_cast h)).1 (hle w hw h)
      linarith
  refine ⟨r.den, r.num.toNat, r.den_pos, (ht _).2 fun w hw ↦ ?_⟩
  have h1 : ((r.num.toNat : ℤ) : ℚ) = r * r.den := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hr0), Rat.mul_den_eq_num]
  have h2 : (0 : ℚ) ≤ ((r.den • w m - r.num.toNat • w u : ℤ) : ℚ) := by
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℚ) r.den) (key w hw)
    rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul, h1, Int.cast_natCast]
    linarith
  rw [map_sub, map_nsmul, map_nsmul]
  exact_mod_cast h2

/-- **Lemma B.2 (3)** (`lem:cd2-toric-cones-cover`), first equality:
$S_{σ ∩ H_u^0} = S_{σ ∩ H_u^+} ∪ S_{σ ∩ H_u^-}$.

Source statement: "We have $S_{\sigma \cap H_u^0} = S_{\sigma \cap H_u^+} \cup S_{\sigma \cap
H_u^-}$ and $S_\sigma = S_{\sigma \cap H_u^+} \cap S_{\sigma \cap H_u^-}$."

The second equality is `dualMonoid_eq_inf`.  Neither needs that the cone is rational. -/
@[paper Lan26m "lem:cd2-toric-cones-cover" "(union)"]
theorem coe_dualMonoid_inf_signedHalfSpace_zero (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))
    (u : M) : (dualMonoid (σ ⊓ signedHalfSpace u 0) : Set M) =
      (dualMonoid (σ ⊓ signedHalfSpace u 1) : Set M) ∪
        dualMonoid (σ ⊓ signedHalfSpace u (-1)) := by
  refine Set.Subset.antisymm (fun m hm ↦ ?_) (Set.union_subset
    (dualMonoid_anti (inf_le_inf_left σ fun v hv ↦ by simp [mem_signedHalfSpace_zero.1 hv]))
    (dualMonoid_anti (inf_le_inf_left σ fun v hv ↦ by simp [mem_signedHalfSpace_zero.1 hv])))
  by_contra h
  simp only [Set.mem_union, SetLike.mem_coe, not_or, mem_dualMonoid, not_forall, not_le] at h
  obtain ⟨⟨v, ⟨hv, hv'⟩, hmv⟩, w, ⟨hw, hw'⟩, hmw⟩ := h
  have hv0 : 0 < characterPairing K u v := (mem_signedHalfSpace_one.1 hv').lt_of_ne fun h ↦
    hmv.not_ge (hm v ⟨hv, by simp [← h]⟩)
  have hw0 : characterPairing K u w < 0 := (mem_signedHalfSpace_neg_one.1 hw').lt_of_ne fun h ↦
    hmw.not_ge (hm w ⟨hw, by simp [h]⟩)
  have h1 : characterPairing K u v • w - characterPairing K u w • v ∈
      σ ⊓ signedHalfSpace u 0 := by
    refine ⟨?_, by simp [mul_comm]⟩
    rw [sub_eq_add_neg, ← neg_smul]
    exact add_mem (smul_mem _ hv0.le hw) (smul_mem _ (neg_nonneg.2 hw0.le) hv)
  have h2 := hm _ h1
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  linarith [mul_neg_of_pos_of_neg hv0 hmw, mul_pos_of_neg_of_neg hw0 hmv]

/-- **Lemma B.2 (3)** (`lem:cd2-toric-cones-cover`), second equality:
$S_σ = S_{σ ∩ H_u^+} ∩ S_{σ ∩ H_u^-}$. -/
@[paper Lan26m "lem:cd2-toric-cones-cover" "(intersection)"]
theorem dualMonoid_eq_inf (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M) :
    dualMonoid σ =
      dualMonoid (σ ⊓ signedHalfSpace u 1) ⊓ dualMonoid (σ ⊓ signedHalfSpace u (-1)) := by
  refine le_antisymm (le_inf (dualMonoid_anti inf_le_left) (dualMonoid_anti inf_le_left)) ?_
  rintro m ⟨h1, h2⟩ v hv
  obtain h | h := le_total 0 (characterPairing K u v)
  · exact h1 v ⟨hv, by simpa using h⟩
  · exact h2 v ⟨hv, by simpa using h⟩

end Parts

/-! ### The monoid of an intersection -/

section Separation

variable [Module.Free ℤ M] [Module.Finite ℤ M] {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- For two rational cones `σ` and `τ` there is a cone, defined by finitely many elements of `M`,
that consists of the differences of the elements of `σ` and `τ`. -/
private theorem exists_finset_forall_nonneg_iff_exists_sub (hσ : IsRationalCone σ)
    (hτ : IsRationalCone τ) : ∃ (γ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (s : Finset M),
      (∀ v, v ∈ γ ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v) ∧
        ∀ v, v ∈ γ ↔ ∃ x ∈ σ, ∃ y ∈ τ, x - y = v := by
  classical
  obtain ⟨a, rfl⟩ := hσ.exists_hull_eq
  obtain ⟨b, rfl⟩ := hτ.exists_hull_eq
  obtain ⟨s, hs⟩ := exists_finset_mem_hull_iff_forall_nonneg' K (a ∪ b.image (-·))
  refine ⟨_, s, hs, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain hw | hw := Finset.mem_union.1 hw
      · exact ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩, 0, zero_mem _, sub_zero _⟩
      · obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
        exact ⟨0, zero_mem _, _, Submodule.subset_span ⟨w, hw', rfl⟩, by
          simp [TensorProduct.tmul_neg]⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, sub_zero _⟩
    | add v w _ _ hv hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      obtain ⟨x', hx', y', hy', rfl⟩ := hw
      exact ⟨_, add_mem hx hx', _, add_mem hy hy', add_sub_add_comm _ _ _ _⟩
    | smul c v _ hv =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact ⟨_, Submodule.smul_mem _ c hx, _, Submodule.smul_mem _ c hy, (smul_sub _ _ _).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [sub_eq_add_neg]
    refine add_mem (Submodule.span_mono (Set.image_mono (by simp)) hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact Submodule.subset_span ⟨-w, by simpa using .inr hw, by simp [TensorProduct.tmul_neg]⟩
    | zero => simp
    | add y z _ _ hy hz => rw [neg_add]; exact add_mem hy hz
    | smul c y _ hy => exact smul_neg (c : K) y ▸ Submodule.smul_mem _ c hy

/-- **Separation.**  If the intersection of two rational cones `σ` and `τ` is a face of both, then
some element of `M` is nonnegative on `σ`, nonpositive on `τ`, and vanishes on each of them exactly
at the points of the intersection. -/
theorem IsRationalCone.exists_mem_dualMonoid_neg_mem (hσ : IsRationalCone σ)
    (hτ : IsRationalCone τ) (h : (σ ⊓ τ).IsFaceOf σ) (h' : (σ ⊓ τ).IsFaceOf τ) :
    ∃ m ∈ dualMonoid σ, -m ∈ dualMonoid τ ∧ σ ⊓ signedHalfSpace m 0 = σ ⊓ τ ∧
      τ ⊓ signedHalfSpace m 0 = σ ⊓ τ := by
  obtain ⟨γ, s, hs, hγ⟩ := exists_finset_forall_nonneg_iff_exists_sub hσ hτ
  have hσγ {v} (hv : v ∈ σ) : v ∈ γ := (hγ v).2 ⟨v, hv, 0, zero_mem _, sub_zero v⟩
  have hτγ {v} (hv : v ∈ τ) : -v ∈ γ := (hγ _).2 ⟨0, zero_mem _, v, hv, zero_sub v⟩
  obtain ⟨t, hts, ht⟩ :=
    (IsFaceOf.lineal γ).exists_subset_forall_mem_iff (f := characterPairing K) hs
  rw [← map_sum] at ht
  set m := ∑ i ∈ t, i
  have hm (v) (hv : v ∈ γ) : 0 ≤ characterPairing K m v := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ (hs v).1 hv i (hts hi)
  refine ⟨m, fun v hv ↦ hm v (hσγ hv), fun v hv ↦ by simpa using hm _ (hτγ hv),
    le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ⟨hv.1, ?_⟩,
    le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ⟨hv.2, ?_⟩⟩
  · obtain ⟨hv, h0⟩ := hv
    obtain ⟨x, hx, y, hy, e⟩ := (hγ _).1 (mem_lineal.1
      ((ht v).2 ⟨hσγ hv, mem_signedHalfSpace_zero.1 h0⟩)).2
    have h1 : v + x = y := by rw [← neg_neg v, ← e]; abel
    exact h.mem_of_add_mem_left hv hx (h1 ▸ ⟨h1 ▸ add_mem hv hx, hy⟩)
  · exact mem_signedHalfSpace_zero.2 ((ht v).1 (mem_lineal.2 ⟨hσγ hv.1, hτγ hv.2⟩)).2
  · obtain ⟨hv, h0⟩ := hv
    obtain ⟨x, hx, y, hy, e⟩ := (hγ _).1 (neg_neg v ▸ (mem_lineal.1 ((ht (-v)).2
      ⟨hτγ hv, by rw [map_neg, mem_signedHalfSpace_zero.1 h0, neg_zero]⟩)).2)
    have h1 : v + y = x := by rw [← e]; abel
    exact h'.mem_of_add_mem_left hv hy (h1 ▸ ⟨hx, h1 ▸ add_mem hv hy⟩)
  · exact mem_signedHalfSpace_zero.2 ((ht v).1 (mem_lineal.2 ⟨hσγ hv.1, hτγ hv.2⟩)).2

/-- If the intersection of two rational cones `σ` and `τ` is a face of both, then
$S_{σ ∩ τ} = S_σ + S_τ$. -/
theorem IsRationalCone.dualMonoid_inf (hσ : IsRationalCone σ) (hτ : IsRationalCone τ)
    (h : (σ ⊓ τ).IsFaceOf σ) (h' : (σ ⊓ τ).IsFaceOf τ) :
    dualMonoid (σ ⊓ τ) = dualMonoid σ ⊔ dualMonoid τ := by
  refine le_antisymm (fun n hn ↦ ?_)
    (sup_le (dualMonoid_anti inf_le_left) (dualMonoid_anti inf_le_right))
  obtain ⟨m, hm, hm', e, -⟩ := hσ.exists_mem_dualMonoid_neg_mem hτ h h'
  rw [← e] at hn
  obtain ⟨a, ha, p, rfl⟩ := (hσ.mem_dualMonoid_inf_iff hm).1 hn
  rw [sub_eq_add_neg, ← smul_neg]
  exact AddSubmonoid.add_mem_sup ha (nsmul_mem hm' p)

end Separation

end FourierMukai.Toric
