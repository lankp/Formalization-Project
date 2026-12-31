/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.Polynomial.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers

/-!
# Two properties of the morphism to projective space of an ample module

Generating sections `s₀, …, sₙ` of an invertible module `ℳ` on `X` define a morphism to `ℙⁿ_S` over
`S`. This file names two properties of these morphisms on which the embedding of `X` by an ample
module rests.

## Main definitions

* `DCAG.AmpleImmersionReduction.TwistPullback`: the morphism pulls `𝒪(1)` back to `ℳ`. It is proved
  in `DCAG.AmpleImmersionReduction.twistPullback`.
* `DCAG.AmpleImmersionReduction.ChartImmersion`: for some power of an ample `ℒ` and suitable
  sections, the morphism is an immersion. It is proved in
  `DCAG.ChartImmersionFinish.chartImmersion`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion
open DCAG.SectionsToProjectiveSpace

universe u

namespace DCAG.AmpleImmersionReduction

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
  [DCAG.Ample.IsInvertibleModule X L]

/-- For every invertible module `ℳ` on `X` with generating sections `s₀, …, sₙ`, a morphism `p : X ⟶
ℙⁿ_S` over `S` that is given on each `X_{sᵢ}` by the ratios `sₖ / sᵢ` pulls `𝒪(1)` back to `ℳ`. -/
def TwistPullback : Prop :=
  ∀ (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (n : ℕ) (s : Fin (n + 1) → Γ(M, ⊤)),
    GeneratesStalks s → ∀ p : X ⟶ projectiveSpaceOver n S,
      p ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f →
        (∀ i, (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
          toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) →
        Nonempty (M ≅ (Scheme.Modules.pullback p).obj (projectiveSpaceTwistingSheaf n S))

/-- If `ℒ` is ample and `f : X ⟶ S` is locally of finite type, some positive power of `ℒ` has
generating sections `s₀, …, sₙ` such that every morphism `p : X ⟶ ℙⁿ_S` over `S` that is given on
each `X_{sᵢ}` by the ratios `sₖ / sᵢ` is an immersion. -/
def ChartImmersion : Prop :=
  DCAG.Ample.IsAmple X L → LocallyOfFiniteType f →
    ∃ (N : ℤ) (n : ℕ) (s : Fin (n + 1) → Γ(tensorPowModule X L N, ⊤)),
      1 ≤ N ∧ GeneratesStalks s ∧
        ∀ p : X ⟶ projectiveSpaceOver n S,
          p ≫ pullback.fst (terminal.from S)
              (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f →
            (∀ i, (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
              toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) →
            IsImmersion p

end DCAG.AmpleImmersionReduction
