/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjLeftGradedTensorGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.Sheaf.LeftGradedModuleBimodule
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Tensor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleSheafFunctorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQuasicoherent
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.FunctorsAndMorphisms.ProjectionFormulaAffine.IsIso0FZE
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine

/-!
# Gluing of morphisms on the charts of a relative `Proj`

Let `X` be the relative `Proj` of a quasi-coherent graded algebra on a scheme `S`. It is covered by
the charts `Proj 𝒜(W)` for the affine opens `W` of `S`. The intersection of the charts over `W` and
`W'` is covered by the charts over the affine opens contained in both. Hence a family of morphisms
of sheaves on the charts agrees on the intersections if it does so for `W' ⊆ W`.

## Main results

* `DCAG.RelativeProj.Situation.image_top_relativeProjChart_inf_le_iSup`: the cover of the
  intersection of two charts.
* `DCAG.RelativeProj.Situation.localApp_relativeProjChart_eq_of_nested`: the reduction of the gluing
  condition to the case `W' ⊆ W`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization DCAG.ProjModuleComparison
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open scoped TensorProduct

universe u

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.RelativeProj.Situation

open DCAG.AlgebraicGeometry.ModuleHomGlue

/-! ### Intersections of charts -/

/-- The intersection of the charts over `W` and `W'` is covered by the charts over the affine opens
contained in `W` and `W'`. -/
theorem image_top_relativeProjChart_inf_le_iSup (s : Situation.{u})
    (W W' : s.base.affineOpens) :
    relativeProjChart s W ''ᵁ ⊤ ⊓ relativeProjChart s W' ''ᵁ ⊤
      ≤ ⨆ m : {m : s.base.affineOpens // m ≤ W ∧ m ≤ W'},
          relativeProjChart s m.1 ''ᵁ ⊤ := by
  simpa only [Scheme.Hom.image_top_eq_opensRange]
    using locallyDirected_relativeProjChart s W W'

/-- Let `Θ W : ℳ|_W ⟶ 𝒩|_W` be morphisms on the charts over the affine opens `W` of the base. If
they agree on the intersections of charts for `W' ⊆ W`, then they agree on all intersections of
charts. -/
theorem localApp_relativeProjChart_eq_of_nested {s : Situation.{u}}
    {M N : (relativeProj s).Modules}
    (Θ : ∀ W : s.base.affineOpens,
      M.restrict (relativeProjChart s W) ⟶ N.restrict (relativeProjChart s W))
    (hnest : ∀ W W' : s.base.affineOpens, W' ≤ W →
      ∀ (V : (relativeProj s).Opens)
        (W₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Opens)
        (W₂ : (AlgebraicGeometry.Proj (s.sectionRingGrading W'.1)).Opens)
        (h₁ : relativeProjChart s W ''ᵁ W₁ = V) (h₂ : relativeProjChart s W' ''ᵁ W₂ = V),
        localApp (relativeProjChart s W) (Θ W) h₁
          = localApp (relativeProjChart s W') (Θ W') h₂)
    (W W' : s.base.affineOpens)
    (W₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Opens)
    (W₂ : (AlgebraicGeometry.Proj (s.sectionRingGrading W'.1)).Opens)
    (V : (relativeProj s).Opens)
    (h₁ : relativeProjChart s W ''ᵁ W₁ = V) (h₂ : relativeProjChart s W' ''ᵁ W₂ = V) :
    localApp (relativeProjChart s W) (Θ W) h₁
      = localApp (relativeProjChart s W') (Θ W') h₂ :=
  DCAG.AlgebraicGeometry.RelativeProjMapTwist.localApp_eq_of_refine (relativeProjChart s) Θ
    (κ := fun T U ↦ {m : s.base.affineOpens // m ≤ T ∧ m ≤ U})
    (fun _ _ m ↦ m.1) (fun T U ↦ U ≤ T)
    (fun _ _ m ↦ m.2.1) (fun _ _ m ↦ m.2.2)
    (image_top_relativeProjChart_inf_le_iSup s)
    (fun i j hij ↦ hnest i j hij) W W' W₁ W₂ V h₁ h₂

end DCAG.RelativeProj.Situation

end
