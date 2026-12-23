/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.Closure
import FourierMukai.Tags.Attribute

/-!
# Lemma 3.1(2): shifting and enlarging `⟨H⟩^[a,b]`

Lemma 3.1(2) of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*:
`⟨H⟩^[a,b]⟦s⟧ = ⟨H⟩^[a-s,b-s]`, and `⟨H⟩^[a,b] ⊆ ⟨H⟩^[a',b']` when `a' ≤ a`,
`b ≤ b'`.

`shiftImage P s` is the paper's `P⟦s⟧` (the isomorphism-closed image of `P` under
the shift), as opposed to Mathlib's preimage operation `ObjectProperty.shift`.

## Main definitions

The definitions of this subject that the statements of [LP26] use are in
`FourierMukai/WeakApproximability/Defs.lean`.

## Main results

* `RelativeWeakApprox.shiftImage_envelope`: Lemma 3.1(2), shift formula.
* `RelativeWeakApprox.envelope_mono`: Lemma 3.1(2), enlargement of the interval.
-/

@[expose] public section

namespace RelativeWeakApprox

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

instance (P : ObjectProperty C) (s : ℤ) : (shiftImage P s).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨Y, hY, ⟨e'⟩⟩
    exact ⟨Y, hY, ⟨e.symm.trans e'⟩⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
lemma shiftImage_shiftInterval (H : C) (a b s : ℤ) :
    shiftImage (shiftInterval H a b) s = shiftInterval H (a - s) (b - s) := by
  ext X
  constructor
  · rintro ⟨Y, ⟨k, hak, hkb, ⟨eY⟩⟩, ⟨eX⟩⟩
    refine ⟨k - s, by omega, by omega, ⟨?_⟩⟩
    let e₁ : (H⟦-k⟧)⟦s⟧ ≅ H⟦-(k - s)⟧ :=
      (shiftFunctorAdd' C (-k) s (-(k - s)) (by omega)).symm.app H
    exact eX.trans (((shiftFunctor C s).mapIso eY).trans e₁)
  · rintro ⟨k, hak, hkb, ⟨eX⟩⟩
    refine ⟨H⟦-(k + s)⟧, ⟨k + s, by omega, by omega, ⟨Iso.refl _⟩⟩, ⟨?_⟩⟩
    exact eX.trans ((shiftFunctorAdd' C (-(k + s)) s (-k) (by omega)).app H)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
lemma shiftImage_shiftImage_neg_le (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (s : ℤ) : shiftImage (shiftImage P s) (-s) ≤ P := by
  rintro X ⟨Y, ⟨Z, hZ, ⟨eY⟩⟩, ⟨eX⟩⟩
  let e : X ≅ Z := eX.trans (((shiftFunctor C (-s)).mapIso eY).trans (shiftShiftNeg Z s))
  exact P.prop_of_iso e.symm hZ

instance (H : C) (a b : ℤ) : (envelope H a b).IsClosedUnderIsomorphisms := by
  unfold envelope
  infer_instance

/-- Monotonicity of the coproduct/extension closure. -/
lemma Coprod_mono {P Q : ObjectProperty C} (h : P ≤ Q) : Coprod P ≤ Coprod Q :=
  Coprod.le (P := P) (Q := Coprod Q) (fun X hX => Coprod.of_mem X (h X hX))

/-- Shifting a member of `Coprod P` gives a member of `Coprod (P⟦s⟧)`: the objects `X` with `X⟦s⟧`
in `Coprod (P⟦s⟧)` contain `P` and are closed under small coproducts and extensions, since `⟦s⟧` is
an autoequivalence preserving both, and `Coprod P` is the smallest such subcategory. -/
lemma map_shift_Coprod (P : ObjectProperty C) (s : ℤ) {X : C}
    (hX : Coprod P X) : Coprod (shiftImage P s) (X⟦s⟧) := by
  have : ((Coprod (shiftImage P s)).inverseImage (shiftFunctor C s)).IsTriangulatedClosed₂ :=
    .mk' fun T hT h₁ h₃ ↦
      (Coprod (shiftImage P s)).ext_of_isTriangulatedClosed₂ _ (T.shift_distinguished hT s) h₁ h₃
  exact Coprod.le (Q := (Coprod (shiftImage P s)).inverseImage (shiftFunctor C s))
    (fun Y hY ↦ .of_mem _ ⟨Y, hY, ⟨Iso.refl _⟩⟩) X hX

/-- Shifting preserves the retract closure as well. -/
lemma map_shift_envelope (H : C) (a b s : ℤ) {X : C}
    (hX : envelope H a b X) : envelope H (a - s) (b - s) (X⟦s⟧) := by
  obtain ⟨Y, hY, ⟨r⟩⟩ := hX
  exact ⟨Y⟦s⟧, by
    have h := map_shift_Coprod (shiftInterval H a b) s hY
    rwa [shiftImage_shiftInterval] at h, ⟨r.map (shiftFunctor C s)⟩⟩

/-- **Lemma 3.1(2)** (`lem:closures2`), shift formula.  The paper's
`⟨H⟩^{[a,b]}[s] = ⟨H⟩^{[a-s,b-s]}`, with `H[a,b] = {H[-k] : a ≤ k ≤ b}`: the paper's shift `[n]` is
Mathlib's `⟦n⟧`, its `[s]` on a subcategory is `shiftImage _ s` and `⟨H⟩^{[a,b]}` is
`envelope H a b`, with the same sign of `s`. (`shiftTail H n₀ = {H⟦n⟧ : n ≥ n₀}` instead raises its
cutoff to `n₀ + s` under `⟦s⟧`, because it is indexed by `H[n]`, not by `H[-k]`.)

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}[s] = \overline{\langle H\rangle}^{[a-s,b-s]}$ and $\overline{\langle
H\rangle}^{[a,b]} \subseteq \overline{\langle H\rangle}^{[a^\prime,b^\prime]}$ for all $s\in
\mathbb{Z}$, $a^\prime\leq a$, and $b\leq b^\prime$. -/
@[paper LP26 "lem:closures2" "(shift)"]
theorem shiftImage_envelope (H : C) (a b s : ℤ) :
    shiftImage (envelope H a b) s = envelope H (a - s) (b - s) := by
  ext X
  constructor
  · rintro ⟨Y, hY, ⟨e⟩⟩
    exact (envelope H (a - s) (b - s)).prop_of_iso e.symm (map_shift_envelope H a b s hY)
  · intro hX
    have h := map_shift_envelope H (a - s) (b - s) (-s) hX
    rw [show a - s - -s = a by omega, show b - s - -s = b by omega] at h
    exact ⟨X⟦-s⟧, h, ⟨(shiftNegShift X s).symm⟩⟩

/-- **Lemma 3.1(2)** (`lem:closures2`), enlargement of the interval.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $\overline{\langle
H\rangle}^{[a,b]}[s] = \overline{\langle H\rangle}^{[a-s,b-s]}$ and $\overline{\langle
H\rangle}^{[a,b]} \subseteq \overline{\langle H\rangle}^{[a^\prime,b^\prime]}$ for all $s\in
\mathbb{Z}$, $a^\prime\leq a$, and $b\leq b^\prime$. -/
@[paper LP26 "lem:closures2" "(enlargement)"]
theorem envelope_mono (H : C) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    envelope H a b ≤ envelope H a' b' := by
  unfold envelope
  exact ObjectProperty.monotone_retractClosure
    (Coprod_mono (shiftInterval_mono H ha hb))

end RelativeWeakApprox
