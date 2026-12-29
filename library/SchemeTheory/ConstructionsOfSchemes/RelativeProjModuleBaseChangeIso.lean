/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Local
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.PushforwardCocycle
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlueHom
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.Divisors.AwayBaseChange
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartTranspose
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartBaseChange
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartHypothesisBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.SectionModule
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeFunctorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.DegreewiseBaseChange
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule

/-!
# The base-change comparison of `ℳ̃` is an isomorphism

Let `g : S' ⟶ S`, let `s` and `s'` be relative `Proj` situations over `S` and `S'`, let `Φ`
identify the graded algebra of `s'` with the pullback of that of `s`, let `Ψ` identify `ℳ'` with
the pullback of `ℳ` degreewise, and let `r = relativeProjBaseChange g Φ hΦ`.
`DCAG.RelativeProj.Situation.moduleSheafBaseChangeHom` is the comparison `r^* ℳ̃ ⟶ ℳ̃'` glued
from the chart comparisons. This file proves that it is an **isomorphism** as soon as the
identifications `Ψ` are.

Invertibility is local on `Proj_{S'}(𝒜')`, which is covered by the charts of the base-change
cover; on the chart over a pair `W' ⊆ g⁻¹W` of affine opens the comparison is, up to the
identifications of the two sides with chart sheaves, the comparison
`DCAG.ProjModuleComparison.moduleMap` of the sheaves of Tag 01M6 across `Proj.map` of the base
change `𝒜(W) ⟶ 𝒜'(W')` of graded section rings. That is invertible by
`DCAG.AlgebraicGeometry.ModuleChartLocality.isIso_moduleMap_of_isIso_extension`, whose chart
hypothesis is `DCAG.AlgebraicGeometry.ModuleChartLocality.isIso_moduleDegreeZeroExtension`: both
the graded section ring and the graded module of sections base-change degreewise over the
degree-zero rings, by `DCAG.RelativeProj.Situation.isBaseChange_pieceMap_gradedBaseChange` and
`DCAG.RelativeProj.Situation.isBaseChange_modulePieceMap_sectionModuleBaseChange`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrictFunctor_map`: invertibility of a
  morphism of sheaves of modules is detected by its restrictions along a jointly surjective family
  of open immersions.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.ProjModuleComparison

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **Invertibility of a morphism of sheaves of modules is local for a jointly surjective family
of open immersions.** -/
public theorem isIso_of_isIso_restrictFunctor_map {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) {I : Type*} {Y : I → Scheme.{u}} (j : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hcov : ∀ x : X, ∃ (i : I) (y : Y i), j i y = x)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (j i)).map φ)) : IsIso φ := by
  refine DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_stalk φ fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcov x
  have : IsIso ((Scheme.Modules.restrictFunctor (j i)).map φ) := h i
  have h3 : IsIso ((Scheme.Modules.restrictFunctor (j i) ⋙ Scheme.Modules.toPresheaf _ ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ) :=
    Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y) _
  have h2 : IsIso ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M ≫
      (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (j i y)).map φ) := by
    rw [← (Scheme.Modules.restrictStalkNatIso (j i) y).hom.naturality φ]
    infer_instance
  have h2' : IsIso ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M ≫
      (TopCat.Presheaf.stalkFunctor Ab.{u} (j i y)).map φ.mapPresheaf) := h2
  exact (isIso_comp_left_iff ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M) _).mp h2'

end AlgebraicGeometry.Scheme.Modules

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

end
