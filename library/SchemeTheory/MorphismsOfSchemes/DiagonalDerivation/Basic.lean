/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalDerivation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.Retraction

/-!
# The derivation axioms for `p₂^♯ b - p₁^♯ b`, before any quotient is taken

[Stacks, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2) builds the comparison
`Ω_{X/S} ≅ C_Δ` out of the section `p₂^♯ b - p₁^♯ b` of the ideal sheaf of the diagonal. This
file proves additivity, the Leibniz rule, vanishing on sections pulled back from `S` and
compatibility with restriction for that section **as exact identities in the ring
`Γ(↑Δ.coborderRange, V)`**, before passing to the conormal sheaf or to any quotient by the
square of the ideal.

The Leibniz identity `delta_mul` is exact,

  `δ(b b') = p₂^♯ b · δ(b') + p₁^♯ b' · δ(b)`,

because `p_j^♯` are ring homomorphisms. Both `p₁^♯ b` and `p₂^♯ b` are lifts of `b` along the
structure map of the closed factorization of the diagonal (`app_liftFst`, `app_liftSnd`).
Replacing one by the other changes the right-hand side by exactly `δ(b) · δ(b')`
(`delta_mul_sub_leibniz`), and that product lies in the square of the ideal
(`delta_mul_delta_mem_sq`).

The first section is about an arbitrary morphism `g : Z ⟶ P` with two retractions; in the second
the two retractions are the two projections of `X ×_S X`.

## Main definitions

* `DCAG.DiagonalDerivation.delta`: for `g : Z ⟶ P` with two retractions `r₁, r₂`, the
  difference `r₂^♯ b - r₁^♯ b` of the two maps they induce on sections.

## Main results

Over an arbitrary morphism with two retractions:

* `DCAG.DiagonalDerivation.delta_zero`, `delta_add`, `delta_neg`, `delta_sub`: additivity.
* `DCAG.DiagonalDerivation.delta_mul`: **the exact Leibniz identity**, with the coefficient of
  `δ(b')` the *second* retraction applied to `b`.
* `DCAG.DiagonalDerivation.delta_appLE_eq_zero`: `delta` vanishes on sections pulled back
  along any `k : Z ⟶ T` that the two retractions agree over.
* `DCAG.DiagonalDerivation.delta_restrict`: compatibility with restriction, in both slots at
  once.

For the diagonal:

## Implementation notes

`AlgebraicGeometry.Scheme.Hom.appLE` carries a containment proof mentioning the morphism, so an
equation between morphisms cannot be rewritten inside it; `DCAG.DiagonalConormal.appLE_congr`
is the transport, and `delta_appLE_eq_zero` goes through it rather than through `rw`. The
containment proofs produced by `appLE_comp_appLE` and by `appLE_map` are anonymous, so the steps
that mention them are written as `calc` chains whose intermediate terms carry explicit
containment proofs and are accepted by proof irrelevance.

`Γ(↑O, V)` and `Γ(P, O.ι ''ᵁ V)` are the same type definitionally but not syntactically, so
`diagonalDelta` is stated at the first spelling and `diagonalDelta_eq` relates it to the
expression over the image open, which elaborates at the second, as in
`DCAG.DiagonalConormal.appLE_opensι_comp`. The `Mul` instance is not found across the second
spelling, so the Leibniz identity is stated with `liftFst` and `liftSnd`.

The ideal sheaf of a closed immersion, which [Stacks, Tag 01C2] writes `idealSheaf`, is
`DCAG.ClosedImmersion.idealSheaf` (`Preliminaries.SheavesOfModules.ClosedImmersion.Defs`).

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalDerivation

/-! ### The difference of two retractions, on sections -/

section TwoRetractions

variable {Z P : Scheme.{u}} (g : Z ⟶ P) (r₁ r₂ : P ⟶ Z) (U : Z.Opens) (W : P.Opens)
  (h₁ : W ≤ r₁ ⁻¹ᵁ U) (h₂ : W ≤ r₂ ⁻¹ᵁ U)

/-- **The difference of the two maps on sections induced by two retractions.** For a section `b`
of `𝒪_Z` over `U`, this is `r₂^♯ b - r₁^♯ b`, a section of `𝒪_P` over `W`. -/
noncomputable def delta (b : Γ(Z, U)) : Γ(P, W) :=
  (r₂.appLE U W h₂).hom b - (r₁.appLE U W h₁).hom b

/-- `delta` is the difference of the two maps on sections, by definition. -/
theorem delta_eq (b : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ b = (r₂.appLE U W h₂).hom b - (r₁.appLE U W h₁).hom b :=
  rfl

/-! #### Additivity -/

/-- `delta` is additive. -/
theorem delta_add (b b' : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ (b + b') =
      delta r₁ r₂ U W h₁ h₂ b + delta r₁ r₂ U W h₁ h₂ b' := by
  simp only [delta_eq, map_add]
  ring

/-! #### The Leibniz identity -/

/-- **The Leibniz identity, exactly:** `δ(bb') = r₂^♯ b · δ(b') + r₁^♯ b' · δ(b)`. The
coefficient of `δ(b')` is `b` through the *second* retraction and the coefficient of `δ(b)` is
`b'` through the *first*. -/
theorem delta_mul (b b' : Γ(Z, U)) :
    delta r₁ r₂ U W h₁ h₂ (b * b') =
      (r₂.appLE U W h₂).hom b * delta r₁ r₂ U W h₁ h₂ b' +
        (r₁.appLE U W h₁).hom b' * delta r₁ r₂ U W h₁ h₂ b := by
  simp only [delta_eq, map_mul]
  ring

/-! #### `delta` lands in the kernel ideal -/

/-! #### Vanishing on sections pulled back along a common factor -/

/-- **`delta` vanishes on sections pulled back along anything the two retractions agree over.**
If `r₁ ≫ k = r₂ ≫ k` then the two maps on sections agree on the image of `k^♯`, so their
difference is zero there. -/
theorem delta_appLE_eq_zero {T : Scheme.{u}} (k : Z ⟶ T) (hk : r₁ ≫ k = r₂ ≫ k) (O : T.Opens)
    (hO : U ≤ k ⁻¹ᵁ O) (a : Γ(T, O)) :
    delta r₁ r₂ U W h₁ h₂ ((k.appLE O U hO).hom a) = 0 := by
  have p₁ : W ≤ (r₁ ≫ k) ⁻¹ᵁ O := h₁.trans (r₁.preimage_mono hO)
  have p₂ : W ≤ (r₂ ≫ k) ⁻¹ᵁ O := h₂.trans (r₂.preimage_mono hO)
  have key : (r₁.appLE U W h₁).hom ((k.appLE O U hO).hom a) =
      (r₂.appLE U W h₂).hom ((k.appLE O U hO).hom a) :=
    calc (r₁.appLE U W h₁).hom ((k.appLE O U hO).hom a)
        = ((k.appLE O U hO ≫ r₁.appLE U W h₁).hom) a := rfl
      _ = ((r₁ ≫ k).appLE O W p₁).hom a :=
            congr($(Scheme.Hom.appLE_comp_appLE r₁ k O U W hO h₁) a)
      _ = ((r₂ ≫ k).appLE O W p₂).hom a :=
            congr($(DCAG.DiagonalConormal.appLE_congr hk O W p₁ p₂) a)
      _ = ((k.appLE O U hO ≫ r₂.appLE U W h₂).hom) a :=
            (congr($(Scheme.Hom.appLE_comp_appLE r₂ k O U W hO h₂) a)).symm
      _ = (r₂.appLE U W h₂).hom ((k.appLE O U hO).hom a) := rfl
  rw [delta_eq, ← key, sub_self]

/-! #### Compatibility with restriction -/

/-- **`delta` commutes with restriction**, in both slots at once: restricting `delta b` from `W`
to a smaller open `W'` of `P` gives `delta` of the restriction of `b` to a smaller open `U'` of
`Z`, provided the two new opens again satisfy the two containments. -/
theorem delta_restrict (U' : Z.Opens) (hU' : U' ≤ U) (W' : P.Opens) (hW' : W' ≤ W)
    (h₁' : W' ≤ r₁ ⁻¹ᵁ U') (h₂' : W' ≤ r₂ ⁻¹ᵁ U') (b : Γ(Z, U)) :
    (P.presheaf.map (homOfLE hW').op).hom (delta r₁ r₂ U W h₁ h₂ b) =
      delta r₁ r₂ U' W' h₁' h₂' ((Z.presheaf.map (homOfLE hU').op).hom b) := by
  have key : ∀ (r : P ⟶ Z) (hr : W ≤ r ⁻¹ᵁ U) (hr' : W' ≤ r ⁻¹ᵁ U'),
      (P.presheaf.map (homOfLE hW').op).hom ((r.appLE U W hr).hom b) =
        (r.appLE U' W' hr').hom ((Z.presheaf.map (homOfLE hU').op).hom b) := by
    intro r hr hr'
    have hW'' : W' ≤ r ⁻¹ᵁ U := hr'.trans (r.preimage_mono hU')
    calc (P.presheaf.map (homOfLE hW').op).hom ((r.appLE U W hr).hom b)
        = ((r.appLE U W hr ≫ P.presheaf.map (homOfLE hW').op).hom) b := rfl
      _ = ((r.appLE U W' hW'').hom) b :=
            congr($(Scheme.Hom.appLE_map r hr (homOfLE hW').op) b)
      _ = ((Z.presheaf.map (homOfLE hU').op ≫ r.appLE U' W' hr').hom) b :=
            (congr($(Scheme.Hom.map_appLE r hr' (homOfLE hU').op) b)).symm
      _ = (r.appLE U' W' hr').hom ((Z.presheaf.map (homOfLE hU').op).hom b) := rfl
  rw [delta_eq, delta_eq, map_sub, key r₂ h₂ h₂', key r₁ h₁ h₁']

end TwoRetractions

end DCAG.DiagonalDerivation

end
