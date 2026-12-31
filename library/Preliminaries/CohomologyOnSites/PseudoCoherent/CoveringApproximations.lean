/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/CoveringApproximations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proof; docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects

/-!
# Approximations over one covering family

Let `(C, O)` be a ringed site. The strictly perfect approximations of an `m`-pseudo-coherent complex
are given over a covering of each object. This file collects them over one family of objects that
covers the final object.

## Main results

* `exists_coversTop_isStrictlyPerfect_of_isPseudoCoherentComplexFrom`, in the namespace
  `AlgebraicGeometry.RingedSite`.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w m

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{m}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

omit [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})] in
/-- An `m`-pseudo-coherent complex has strictly perfect approximations in the degrees `≥ m` over a
family of objects that covers the final object. -/
theorem exists_coversTop_isStrictlyPerfect_of_isPseudoCoherentComplexFrom
    (E : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (m : ℤ)
    (hE : X.IsPseudoCoherentComplexFrom E m) :
    ∃ (κ : Type (max u v)) (V : κ → X.C), X.J.CoversTop V ∧
      ∀ k, ∃ P : CochainComplex
          (SheafOfModules.{m} ((ringSheaf X.O).over (V k))) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over (V k)) P ∧
          ∃ α : P ⟶ X.restrictComplex E (V k),
            (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
              Epi (HomologicalComplex.homologyMap α m) := by
  choose S hS h using hE
  exact ⟨Σ U : X.C, Σ V : X.C, {f : V ⟶ U // S U f}, fun i ↦ i.2.1, fun U ↦ X.J.superset_covering
    ((Sieve.generate_le_iff _ _).2 fun V f hf ↦ ⟨⟨U, V, f, hf⟩, ⟨𝟙 V⟩⟩) (hS U),
    fun i ↦ h _ i.2.2.1 i.2.2.2⟩

end AlgebraicGeometry.RingedSite

end
