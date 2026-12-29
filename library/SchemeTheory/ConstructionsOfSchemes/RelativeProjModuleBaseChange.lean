/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.SectionModule
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeFunctorial
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQuasicoherent

/-!
# The sheaf attached to a graded module on a relative projective spectrum, and base change

Let `g : S' ⟶ S` be a morphism of schemes, let `s` and `s'` be relative `Proj` situations over
`S` and `S'`, let `Φ` identify the graded algebra of `s'` with the pullback of that of `s`, and
let `r = relativeProjBaseChange g Φ hΦ : Proj_{S'}(𝒜') ⟶ Proj_S(𝒜)` be the base-change morphism
of the two relative projective spectra. Let `ℳ` be a graded `𝒜`-module, `ℳ'` a graded
`𝒜'`-module, and let `Ψ` identify `ℳ'` with the pullback of `ℳ` degreewise.

This file constructs the comparison

`r^* ℳ̃ ⟶ ℳ̃'`

on each chart of `Proj_{S'}(𝒜')`. The charts are indexed by pairs `W' ⊆ g⁻¹W` of affine opens of
`S'` and of `S`, as they are for the base-change morphism of schemes itself: an affine open of
`S'` need not map into any single affine open of `S`, so there is no choice-free indexing by
affine opens of `S'` alone.

On the chart over such a pair the comparison is the absolute one. The chart of `Proj_{S'}(𝒜')`
over `W'` maps to the chart of `Proj_S(𝒜)` over `W` by `AlgebraicGeometry.Proj.map` of the base
change `𝒜(W) ⟶ 𝒜'(W')` of graded section rings, `ℳ̃` pulled back along a morphism factoring
through a chart is the pullback of the chart sheaf, and the chart sheaves are the sheaves of Tag
01M6 of the graded modules of sections, between which the base change of graded modules of
sections induces `DCAG.ProjModuleComparison.moduleMap`.

## Main results

* `DCAG.RelativeProj.Situation.relativeProjChart_comp_relativeProjBaseChange_eq`: the chart of
  `Proj_{S'}(𝒜')` over `W'` followed by `r` is `Proj.map` of the base change of graded section
  rings followed by the chart of `Proj_S(𝒜)` over `W`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.ProjModuleComparison
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open scoped DCAG.GradedLocalization

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.RelativeProj.Situation

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)
  (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ)))
  {ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra}
  {ℳ' : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s'.algebra}
  (Ψ : ∀ n : ℤ, (Scheme.Modules.pullback g).obj (ℳ.piece n) ⟶ ℳ'.piece n)
/-! ### The factorization of a chart of the new spectrum through a chart of the old -/

/-- **The chart of `Proj_{S'}(𝒜')` over `W'` followed by the base-change morphism factors through
the chart of `Proj_S(𝒜)` over `W`**, by `AlgebraicGeometry.Proj.map` of the base change of the
graded section rings. This is
`DCAG.RelativeProj.Situation.relativeProjChart_comp_relativeProjBaseChange` with the chart
comparison morphism unfolded to the shape the pullback comparison of `ℳ̃` consumes. -/
public theorem relativeProjChart_comp_relativeProjBaseChange_eq
    (p : (baseChangeCover g).I₀) :
    relativeProjChart s' p.1.1 ≫ relativeProjBaseChange g Φ hΦ
      = AlgebraicGeometry.Proj.map (gradedBaseChange g Φ p.1.2.1 p.1.1.1 p.2)
          (irrelevant_le_gradedBaseChange g Φ p.1.2 p.1.1 p.2 hΦ)
        ≫ relativeProjChart s p.1.2 :=
  relativeProjChart_comp_relativeProjBaseChange g Φ hΦ p

end DCAG.RelativeProj.Situation

end
