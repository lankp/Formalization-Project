/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.TerminalPullback

/-!
# The Segre embedding over a base, from the Segre embedding over the terminal scheme

A closed immersion of the product of the integral models of `ℙⁿ` and `ℙᵐ` into that of `ℙ^{nm+n+m}`
gives by base change a closed immersion over every scheme `S`.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits DCAG.CategoryTheory

namespace DCAG.AlgebraicGeometry.SegreEmbedding

universe u

variable (n m : ℕ) (S : Scheme.{u})

/-! ### The morphism induced by an absolute Segre morphism -/

variable (σ : projectiveSpaceOver m (projectiveSpaceAtUniverse.{u} n) ⟶
  projectiveSpaceAtUniverse.{u} (n * m + n + m))

/-- The morphism over `S` induced by a morphism `σ` of the integral models, by base change along
the unique morphism from `S` to the terminal scheme. -/
noncomputable def segreOver :
    pullback (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S) ⟶
      projectiveSpaceOver (n * m + n + m) S :=
  TerminalPullback.baseChangeMap S (projectiveSpaceAtUniverse.{u} n)
    (projectiveSpaceAtUniverse.{u} m) (projectiveSpaceAtUniverse.{u} (n * m + n + m)) σ

/-- The induced morphism is a morphism over `S`. -/
theorem segreOver_comp_over :
    segreOver n m S σ ≫ (projectiveSpaceOver (n * m + n + m) S ↘ S) =
      pullback.fst (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S) ≫
        (projectiveSpaceOver n S ↘ S) :=
  TerminalPullback.baseChangeMap_comp_fst S (projectiveSpaceAtUniverse.{u} n)
    (projectiveSpaceAtUniverse.{u} m) (projectiveSpaceAtUniverse.{u} (n * m + n + m)) σ

/-- Closed immersions are stable under base change, so a closed immersion of the integral models
induces one over every base scheme. -/
theorem isClosedImmersion_segreOver (hσ : IsClosedImmersion σ) :
    IsClosedImmersion (segreOver n m S σ) :=
  TerminalPullback.baseChangeMap_mem S (projectiveSpaceAtUniverse.{u} n)
    (projectiveSpaceAtUniverse.{u} m) (projectiveSpaceAtUniverse.{u} (n * m + n + m)) σ
    @IsClosedImmersion hσ

/-- There is a closed immersion of the fibre product over the terminal scheme of the integral models
of `ℙⁿ` and `ℙᵐ` into the integral model of `ℙᴺ`, `N = n * m + n + m`. -/
def AbsoluteSegre (n m : ℕ) : Prop :=
  ∃ σ : projectiveSpaceOver m (projectiveSpaceAtUniverse.{u} n) ⟶
    projectiveSpaceAtUniverse.{u} (n * m + n + m), IsClosedImmersion σ

/-- If the integral models have a Segre embedding, then for every scheme `S` there is a closed
immersion of `ℙⁿ_S ×_S ℙᵐ_S` into `ℙᴺ_S` over `S`, `N = n * m + n + m`. -/
theorem exists_segreEmbedding_of_absolute (h : AbsoluteSegre.{u} n m) :
    ∃ f : pullback (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S) ⟶
        projectiveSpaceOver (n * m + n + m) S,
      IsClosedImmersion f ∧
        f ≫ (projectiveSpaceOver (n * m + n + m) S ↘ S) =
          pullback.fst (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S) ≫
            (projectiveSpaceOver n S ↘ S) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨segreOver n m S σ, isClosedImmersion_segreOver n m S σ hσ, segreOver_comp_over n m S σ⟩

end DCAG.AlgebraicGeometry.SegreEmbedding
