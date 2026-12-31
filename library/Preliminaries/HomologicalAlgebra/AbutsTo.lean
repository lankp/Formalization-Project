/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/AbutsTo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.ConvergenceNat

/-!
# Abutment of a spectral sequence

## Main definitions

* `CategoryTheory.SpectralSequence.AbutsTo`: the terms of the infinity page are the graded pieces
  of a finite decreasing filtration on each `H n`.

## Main results

* `CategoryTheory.SpectralSequence.AbutsTo.shiftStart`: the abutment does not change when the
  spectral sequence is read from a later page.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cohomological spectral sequence `E` abuts to `H` if it has an infinity page and, for every
`n`, there is a finite decreasing filtration on `H n` whose graded pieces are isomorphic to the
terms `E_∞^{p,n-p}`. -/
def AbutsTo {r₀ : ℤ} (E : CohomologicalSpectralSequence C r₀) (H : ℤ → C) : Prop :=
  (∀ p q : ℤ, E.HasPageInfinityAt (p, q)) ∧
    ∃ (F : ∀ n : ℤ, ℤ → Subobject (H n)) (hF : ∀ n : ℤ, Antitone (F n)),
      (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ F n a = ⊤ ∧ F n b = ⊥) ∧
      ∀ p q : ℤ, Nonempty
        (E.pageInfinity (p, q) ≅
          cokernel (Subobject.ofLE (F (p + q) (p + 1)) (F (p + q) p)
            (hF (p + q) (by lia))))

/-- If `E` abuts to `H`, then so does `E` read from a later page. -/
theorem AbutsTo.shiftStart {r₀ r₁ : ℤ} {E : CohomologicalSpectralSequence C r₀} {H : ℤ → C}
    (hE : AbutsTo E H) (h : r₀ ≤ r₁) : AbutsTo (E.shiftStart h) H := by
  obtain ⟨hinf, F, hF, hbounds, hgr⟩ := hE
  refine ⟨fun p q ↦ have := hinf p q; inferInstance, F, hF, hbounds, fun p q ↦ ?_⟩
  have : E.HasPageInfinityAt (p, q) := hinf p q
  exact ⟨SpectralSequence.shiftStartPageInfinityIso E h (p, q) ≪≫ (hgr p q).some⟩

end CategoryTheory.SpectralSequence
