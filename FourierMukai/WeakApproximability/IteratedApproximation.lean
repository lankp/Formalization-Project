/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.Pretriangulated
public import FourierMukai.WeakApproximability.ZeroDetectingGenerator
public import FourierMukai.WeakApproximability.Aisle
public import FourierMukai.WeakApproximability.Closure
public import FourierMukai.WeakApproximability.Shift
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Tactic
public import FourierMukai.Tags.Attribute

/-!
# Lemma 3.4: iterated weak approximation

For weak approximation data `(H, T^{≤0}, A)`, this file constructs, for every
`F ∈ T^{≤0}` and integer `m ≥ 1`, a distinguished triangle
`E_m ⟶ F ⟶ D_m ⟶ E_m⟦1⟧` with
`E_m ∈ ⟨H⟩^[1-m-A,A] ∩ T^{≤0}` and `D_m ∈ T^{≤-m}`.

The proof is by induction.  Mathlib's rotated octahedron `Octahedron'` directly supplies the cocone
triangle needed in the induction step; no separate octahedral hypothesis is introduced.

**Ambient hypothesis.** `WeakApproximationData` is defined in
`FourierMukai.WeakApproximability` using only `Pretriangulated`.  The theorem additionally assumes
`IsTriangulated C`, as does LP26's standing notion of a triangulated category.  This supplies
precisely the octahedron axiom used in the proof.  The intersection in the conclusion is written as
the conjunction of envelope membership and aisle membership.

## Main results

* `FourierMukai.WeakApproximability.exists_distTriang_envelope_le_of_le_zero`: Lemma 3.4 (iterated
  weak approximation): for `F ∈ T^{≤0}` and `m ≥ 1` there is a distinguished triangle
  `E ⟶ F ⟶ D ⟶ E⟦1⟧` with `E ∈ ⟨H⟩^[1-m-A,A] ∩ T^{≤0}` and `D ∈ T^{≤-m}`.
* `FourierMukai.WeakApproximability.exists_distTriang_envelope_le_of_le`: Lemma 3.4 for the objects
  of `T^{≤n}`, by shifting.
* `FourierMukai.WeakApproximability.exists_distTriang_envelope_le_neg_one_of_le`: Remark 5.1, the
  stage on `D_U` of the proof of Theorem 1.1: Lemma 3.4 with `m = A + 2`, shifted back.

## References

* [LP26, Lemma 3.4, Remark 5.1]
-/

public section

namespace FourierMukai.WeakApproximability


open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two successive approximations by objects of an envelope make one: for distinguished triangles
`E ⟶ F ⟶ D ⟶ E⟦1⟧` and `E' ⟶ D ⟶ D' ⟶ E'⟦1⟧` with `E` and `E'` in `⟨H⟩^[p,q]`, the composite
`F ⟶ D ⟶ D'` is the second morphism of a distinguished triangle whose first object is in
`⟨H⟩^[p,q]`. -/
theorem exists_distTriang_comp_of_envelope [IsTriangulated C] {H E F D E' D' : C} {p q : ℤ}
    {a : E ⟶ F} {f : F ⟶ D} {b : D ⟶ E⟦(1 : ℤ)⟧} (hT : Triangle.mk a f b ∈ distTriang C)
    {a' : E' ⟶ D} {f' : D ⟶ D'} {b' : D' ⟶ E'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk a' f' b' ∈ distTriang C)
    (hE : envelope.{v} H p q E) (hE' : envelope.{v} H p q E') :
    ∃ (E₁ : C) (a₁ : E₁ ⟶ F) (b₁ : D' ⟶ E₁⟦(1 : ℤ)⟧),
      Triangle.mk a₁ (f ≫ f') b₁ ∈ distTriang C ∧ envelope.{v} H p q E₁ := by
  obtain ⟨E₁, a₁, b₁, hT₁⟩ := distinguished_cocone_triangle₁ (f ≫ f')
  let o := Triangulated.someOctahedron' (rfl : f ≫ f' = f ≫ f') hT hT' hT₁
  let _ := envelope_isTriangulatedClosed₂ H p q
  exact ⟨E₁, a₁, b₁, hT₁,
    (envelope.{v} H p q).ext_of_isTriangulatedClosed₂ o.triangle o.mem hE hE'⟩

/-- **Lemma 3.4** (`lem:iterate`), iterated weak approximation.  For weak approximation data
`W`, every `F` in its degree-zero aisle and every integer `m ≥ 1` admit a
distinguished triangle `E ⟶ F ⟶ D ⟶ E⟦1⟧` with `E ∈ ⟨H⟩^[1-m-A,A] ∩ T^{≤0}` and `D ∈ T^{≤-m}`.

The additional `[IsTriangulated C]` assumption (compared with the bare `WeakApproximationData`
structure) is LP26's octahedron axiom.

Source statement: Let $(H,\mathcal{T}^{\leq 0},A)$ be weak approximation data for $\mathcal{T}$. For
every $F\in \mathcal{T}^{\leq 0}$ and every $m\geq 1$, there exists a distinguished triangle $E_m\to
F\to D_m\to E_m[1]$ with $E_m\in \overline{\langle H\rangle}^{[1-m-A,A]} \cap \mathcal{T}^{\leq 0}$
and $D_m\in \mathcal{T}^{\leq -m}$. -/
@[paper LP26 "lem:iterate"]
theorem exists_distTriang_envelope_le_of_le_zero (W : WeakApproximationData.{v} C)
    [IsTriangulated C]
    {F : C} (hF : W.t.le 0 F) {m : ℤ} (hm : 1 ≤ m) :
    ∃ (E D : C) (a : E ⟶ F) (f : F ⟶ D) (b : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a f b ∈ distTriang C ∧
      envelope.{v} W.G (1 - m - W.A) W.A E ∧ W.t.le 0 E ∧ W.t.le (-m) D := by
  induction m, hm using Int.leInduction with
  | base =>
      obtain ⟨E, D, a, f, b, hT, hE, hD⟩ := W.exists_triangle F hF
      refine ⟨E, D, a, f, b, hT, ?_, ?_, ?_⟩
      · have heq : 1 - (1 : ℤ) - W.A = -W.A := by ring
        rw [heq]
        exact hE
      · exact mem_le_zero_of_distinguished_triangle W.t a f b hT
          (by norm_num) hF hD
      · exact hD
  | succ m hm ih =>
      obtain ⟨E, D, a, f, b, hT, hE, _hEa, hD⟩ := ih
      obtain ⟨E', D', a', f', b', hT', hE', hD'⟩ :=
        W.exists_triangle (D⟦-m⟧) (W.t.le_shift (-m) (-m) 0 (by ring) D hD)
      obtain ⟨a₂, u, b₂, hT₂⟩ := exists_distTriang_of_shift (neg_add_cancel m) hT'
      have hE'shift : envelope.{v} W.G (-W.A - m) (W.A - m) (E'⟦m⟧) :=
        map_shift_envelope W.G (-W.A) W.A m hE'
      have hEold : envelope.{v} W.G (1 - (m + 1) - W.A) W.A E :=
        envelope_mono W.G (by lia) (by lia) E hE
      have hEnew : envelope.{v} W.G (1 - (m + 1) - W.A) W.A (E'⟦m⟧) :=
        envelope_mono W.G (by lia) (by lia) (E'⟦m⟧) hE'shift
      obtain ⟨E₁, a₁, b₁, hT₁, hE₁⟩ := exists_distTriang_comp_of_envelope hT hT₂ hEold hEnew
      have hD₁ : W.t.le (-(m + 1)) (D'⟦m⟧) := by
        have h := W.t.le_shift (-1) m (-1 - m) (by ring) D' hD'
        have heq : -(m + 1) = -1 - m := by ring
        rw [heq]
        exact h
      refine ⟨E₁, D'⟦m⟧, a₁, f ≫ u, b₁, hT₁, hE₁, ?_, hD₁⟩
      exact mem_le_zero_of_distinguished_triangle W.t a₁ (f ≫ u) b₁ hT₁
        (by lia) hF hD₁

/-- Iterated weak approximation in any degree: Lemma 3.4 (`lem:iterate`), applied to `F⟦n⟧` and
shifted back.  For weak approximation data `W`, `F` in the aisle `T^{≤n}` and `m ≥ 1`, there is a
distinguished triangle `E ⟶ F ⟶ D ⟶ E⟦1⟧` with `E ∈ ⟨H⟩^[1-m-A+n,A+n] ∩ T^{≤n}` and
`D ∈ T^{≤n-m}`. -/
theorem exists_distTriang_envelope_le_of_le (W : WeakApproximationData.{v} C)
    [IsTriangulated C] {F : C} {n : ℤ} (hF : W.t.le n F) {m : ℤ} (hm : 1 ≤ m) :
    ∃ (E D : C) (a : E ⟶ F) (f : F ⟶ D) (b : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a f b ∈ distTriang C ∧
      envelope.{v} W.G (1 - m - W.A + n) (W.A + n) E ∧ W.t.le n E ∧ W.t.le (n - m) D := by
  obtain ⟨E, D, a, f, b, hT, hE, hE0, hD⟩ :=
    exists_distTriang_envelope_le_of_le_zero W (W.t.le_shift n n 0 (by simp) F hF) hm
  obtain ⟨a', f', b', hT'⟩ := exists_distTriang_of_shift (add_neg_cancel n) hT
  refine ⟨E⟦-n⟧, D⟦-n⟧, a', f', b', hT', ?_, W.t.le_shift 0 (-n) n (by simp) E hE0,
    W.t.le_shift (-m) (-n) (n - m) (by ring) D hD⟩
  simpa only [sub_neg_eq_add] using map_shift_envelope W.G (1 - m - W.A) W.A (-n) hE

/-- **Remark 5.1** (unlabelled), the stage on `D_U` of the proof of Theorem 1.1
(`thm:glueing_weak_approx`).  For weak approximation data `W = (H, T^{≤0}, A)` and `M ∈ T^{≤A+1}`,
there is a distinguished triangle `V ⟶ M ⟶ R ⟶ V⟦1⟧` with `V ∈ ⟨H⟩^[-A,2A+1]` and
`R ∈ T^{≤-1}`: Lemma 3.4 (`lem:iterate`), applied to `M⟦A+1⟧` with `m = A+2` and shifted back,
in place of the estimate for approximable categories.  In the proof, `M = j^*N` and `W` are the
weak approximation data `(G_U, D_U^{≤0}, A)` of `D_U`.

Source statement (Remark 5.1): (On $\mathcal{D}_U$) The octahedra are those in the last paragraph
of the proof of \cite[Theorem 5.1]{Burke/Neeman/Pauwels:2023}. Here \Cref{lem:iterate} is in place
of the estimate for approximable categories used in loc.\ cit.

Source statement (proof of Theorem 1.1): Apply \Cref{lem:iterate} to the weak approximation data
$(G_U,\mathcal{D}_U^{\leq 0},A)$ [...] and the object $(j^\ast N)[K]$, with $K+1$ in place of $m$.
[...] Shifting by $[-K]$ yields a distinguished triangle $V\xrightarrow{c} j^\ast N\to R\to V[1]$.
By \Cref{lem:closures}\eqref{lem:closures2}, $V\in \overline{\langle G_U\rangle}^{[-A,A+K]} =
\overline{\langle G_U\rangle}^{[-A,2A+1]}$. Moreover, $R\in \mathcal{D}_U^{\leq -K-1}[-K] =
\mathcal{D}_U^{\leq -1}$. -/
@[paper LP26 "5.1" "(on D_U)"]
theorem exists_distTriang_envelope_le_neg_one_of_le (W : WeakApproximationData.{v} C)
    [IsTriangulated C] {M : C} (hM : W.t.le (W.A + 1) M) :
    ∃ (V R : C) (c : V ⟶ M) (r : M ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk c r d ∈ distTriang C ∧ envelope.{v} W.G (-W.A) (2 * W.A + 1) V ∧
        W.t.le (-1) R := by
  obtain ⟨V, R, c, r, d, hT, hV, -, hR⟩ :=
    exists_distTriang_envelope_le_of_le W hM (m := W.A + 2) (by have := W.A_pos; lia)
  refine ⟨V, R, c, r, d, hT, ?_, ?_⟩
  · rwa [show 1 - (W.A + 2) - W.A + (W.A + 1) = -W.A by ring,
      show W.A + (W.A + 1) = 2 * W.A + 1 by ring] at hV
  · rwa [show W.A + 1 - (W.A + 2) = -1 by ring] at hR

end FourierMukai.WeakApproximability
