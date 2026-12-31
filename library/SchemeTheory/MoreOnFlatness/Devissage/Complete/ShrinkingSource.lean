/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.ShrinkingFinalTarget

/-!
# Standard shrinkings of a complete dévissage near the point

A complete dévissage of $F/X/S$ at $x$ has a standard shrinking whose open of the source lies in a
given neighbourhood of $x$.

## Main results

* `AlgebraicGeometry.exists_shrinkingPlan_source`: a plan in the neighbourhood
* `AlgebraicGeometry.NonemptyCompleteDevissageAt.exists_standardShrinking_source`: the standard
  shrinking

## References

* [Stacks Project, Tag 05HM](https://stacks.math.columbia.edu/tag/05HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A chain with distinguished points at `x` has a plan whose open of the source lies in a given
neighbourhood of `x`. -/
lemma exists_shrinkingPlan_source {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) (hfx : f x = s) (U : X.Opens)
    (hx : x ∈ U) :
    ∃ (S' : S.Opens) (X' : X.Opens) (W : (finalTargetScheme P).Opens),
      X' ≤ U ∧ Nonempty (ShrinkingPlan P S' X' W) := by
  induction P with
  | @last X f F hl hq ht x D hzero p =>
    subst s
    obtain ⟨D, rank, α, η, hη, hα⟩ := D
    obtain ⟨A, hA, y, hyA⟩ := p
    cases hA
    cases hyA
    obtain ⟨V, d, hVd, hyV, hall⟩ := exists_shrinkingOpens_source f F x A U hx
    obtain ⟨S', X', B, hB, hXU⟩ := hall V d hVd hyV le_rfl
    exact ⟨S', X', B.Y', hXU, ⟨⟨B, (inf_eq_left.mpr B.smooth_over_base).symm⟩⟩⟩
  | @more X f F hl hq ht x D hqC htC hlY tail p pt ih =>
    subst s
    obtain ⟨D, rank, α, η, hη, hα⟩ := D
    obtain ⟨A, hA, y, hyA⟩ := p
    cases hA
    cases hyA
    obtain ⟨V, d, hVd, hyV, hall⟩ := exists_shrinkingOpens_source f F x A U hx
    obtain ⟨S₂, X₂, W, hX₂V, ⟨At⟩⟩ := ih A.g_y V hyV
    obtain ⟨b, c, hb, hc, hs₂, hy₂, hXS⟩ := At.exists_sections
    obtain ⟨S₃, X₃, B, hB, hXU⟩ := hall X₂ c hc hy₂ hX₂V
    have hsub : S₃ ≤ S₂ := fun t ht ↦ by
      obtain ⟨q, hq', rfl⟩ := B.smooth_surjOn t ht
      exact hXS (hB.le hq').1
    have Bt := ShrinkingPlan.restrict pt At A.g_y S₃ B.base_section B.base_standard hsub B.mem_base
    rw [← hB] at Bt
    exact ⟨S₃, X₃, W, hXU, ⟨⟨B, Bt⟩⟩⟩

namespace NonemptyCompleteDevissageAt

/-- A nonempty complete dévissage of `F/X/S` at `x` has a standard shrinking whose open of the
source lies in a given neighbourhood of `x`. -/
@[stacks 05HM "(3)"]
theorem exists_standardShrinking_source {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : NonemptyCompleteDevissageAt f F x) (U : X.Opens) (hx : x ∈ U) :
    ∃ E : NonemptyCompleteDevissageAt.StandardShrinking f F x D, E.X' ≤ U := by
  obtain ⟨S', X', W, hXU, ⟨A⟩⟩ := exists_shrinkingPlan_source D.pointed rfl U hx
  obtain ⟨E, -, rfl⟩ := D.exists_standardShrinking_of_shrinkingPlan A
  exact ⟨E, hXU⟩

end NonemptyCompleteDevissageAt

end AlgebraicGeometry

end
