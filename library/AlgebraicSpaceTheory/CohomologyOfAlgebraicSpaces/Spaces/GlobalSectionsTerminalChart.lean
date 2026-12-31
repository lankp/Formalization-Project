/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsTerminalChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatGlobalSectionsRingHom

/-!
# The global functions of an algebraic space with a final étale chart

The global functions of an algebraic space `X` are compatible families of functions on its étale
charts. If `X` has a final étale chart `V`, then they are the functions on the scheme `V`. An affine
algebraic space has such a chart, and its scheme is affine.

## Main definitions

* `AlgebraicGeometry.Space.globalSectionsChartRingEquiv`: `Γ(X, 𝒪_X) ≃+* Γ(V, 𝒪_V)`.

## Main results

* `AlgebraicGeometry.Space.exists_isTerminal_isAffine_chart`: an affine algebraic space has a final
  étale chart with affine scheme.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The global functions of `X` are the functions on the scheme of a final étale chart `V`, by
restriction to `V`. -/
def globalSectionsChartRingEquiv (X : AlgebraicSpaces B S hS) {V : SmallEtale B S hS X.1}
    (hV : IsTerminal V) :
    RingCat.sectionsSubring (structureRingSheaf B S hS X).obj ≃+*
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V), ⊤) :=
  RingEquiv.ofBijective (globalSectionsChartEval B S hS X V)
    (bijective_globalSectionsChartEval_of_isTerminal B S hS X hV)

/-- The isomorphism `globalSectionsChartRingEquiv` is the restriction to the final chart. -/
theorem globalSectionsChartRingEquiv_apply (X : AlgebraicSpaces B S hS)
    {V : SmallEtale B S hS X.1} (hV : IsTerminal V)
    (a : RingCat.sectionsSubring (structureRingSheaf B S hS X).obj) :
    globalSectionsChartRingEquiv B S hS X hV a = globalSectionsChartEval B S hS X V a :=
  rfl

/-- An affine algebraic space has a final étale chart with affine scheme. -/
theorem exists_isTerminal_isAffine_chart (X : AlgebraicSpaces B S hS)
    (hX : IsAffineSpace B S hS X.1) :
    ∃ V : SmallEtale B S hS X.1, Nonempty (IsTerminal V) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V)) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hX
  exact ⟨etaleChartOfIso B S hS e, ⟨isTerminalEtaleChartOfIso B S hS e⟩, hT⟩

end AlgebraicGeometry.Space

end

end
