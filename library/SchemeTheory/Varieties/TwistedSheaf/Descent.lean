/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport

/-!
# The Euler polynomial by induction on the dimension of the support

The Euler characteristics of the twists `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}` of a coherent sheaf on a
proper scheme over a field are the values of a polynomial which is zero or of total degree at most
`dim Supp ℱ`. This is reduced to two facts: twisting preserves the Euler characteristic in
dimension zero, and a first difference is a difference for two sheaves of smaller dimension.

## Main results

* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_eulerCharacteristic_twist_eq`: the
  polynomial, by induction on the dimension.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

attribute [local instance] twistedSheaf_isCoherent

/-- Let `dim` be a function from modules to `ℕ` such that twisting preserves the Euler
characteristic of every coherent `𝒢` with `dim 𝒢 = 0`, and such that for every other coherent `𝒢`
each first difference of the Euler characteristics of the twists of `𝒢` is the difference of those
of two coherent sheaves of smaller `dim`. Let `ℱ` be coherent with `dim ℱ ≤ dim Supp ℱ` if the
support is not empty. Then the Euler characteristics of the twists of `ℱ` are the values of a
rational polynomial which is zero or of total degree at most `dim Supp ℱ`. -/
theorem exists_eulerPolynomial_twistedSheaf_of_eulerCharacteristic_twist_eq
    (dim : X.Modules → ℕ)
    (hbase : ∀ (G : X.Modules) (_ : SheafOfModules.IsCoherent G), dim G = 0 →
      ∀ n : Fin r → ℤ,
        eulerCharacteristic k f (twistedSheaf G L n) = eulerCharacteristic k f G)
    (hstep : ∀ (G : X.Modules) (_ : SheafOfModules.IsCoherent G), dim G ≠ 0 → ∀ i : Fin r,
      ∃ (G₁ G₂ : X.Modules) (_ : SheafOfModules.IsCoherent G₁)
        (_ : SheafOfModules.IsCoherent G₂), dim G₁ < dim G ∧ dim G₂ < dim G ∧
        ∀ n : Fin r → ℤ,
          (eulerCharacteristic k f (twistedSheaf G L (Function.update n i (n i + 1))) : ℚ) -
              eulerCharacteristic k f (twistedSheaf G L n) =
            eulerCharacteristic k f (twistedSheaf G₁ L n) -
              eulerCharacteristic k f (twistedSheaf G₂ L n))
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F)
    (hdim : SheafOfModules.supp F ≠ ∅ →
      (dim F : WithBot ℕ∞) ≤ topologicalKrullDim (SheafOfModules.supp F)) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤ topologicalKrullDim (SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P =
        eulerCharacteristic k f (twistedSheaf F L n) := by
  by_cases hsupp : SheafOfModules.supp F = ∅
  · exact exists_eulerPolynomial_twistedSheaf_of_supp_eq_empty k f L F hF hsupp
  obtain ⟨P, hdeg, hP⟩ := MvPolynomial.exists_totalDegree_le_of_dimension_descent
    (S := {G : X.Modules // SheafOfModules.IsCoherent G}) (fun G ↦ dim G.1)
    (fun G n ↦ have := G.2; (eulerCharacteristic k f (twistedSheaf G.1 L n) : ℚ))
    (fun ⟨G, hG⟩ hG0 ↦ ⟨MvPolynomial.C (eulerCharacteristic k f G : ℚ),
      (MvPolynomial.totalDegree_C _).le, fun n ↦
        (MvPolynomial.eval_C _).trans (congrArg Int.cast (hbase G hG hG0 n).symm)⟩)
    (fun ⟨G, hG⟩ hG0 i ↦
      let ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, h⟩ := hstep G hG hG0 i
      ⟨⟨G₁, hG₁⟩, ⟨G₂, hG₂⟩, h₁, h₂, h⟩) ⟨F, hF⟩
  exact ⟨P, .inr (MvPolynomial.coe_totalDegree_le_of_totalDegree_le hdeg (hdim hsupp)), hP⟩

end AlgebraicGeometry

end
