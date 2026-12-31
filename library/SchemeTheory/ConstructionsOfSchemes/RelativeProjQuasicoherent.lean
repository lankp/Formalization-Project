/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleSheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent

/-!
# The sheaves on a relative `Proj` are quasi-coherent

The sheaf `ℳ~` of a graded module and the twisting sheaves `𝒪(n)` on a relative `Proj` are
quasi-coherent, since they are glued from quasi-coherent sheaves on the charts.

## Main results

* `DCAG.RelativeProj.Situation.iSup_opensRange_relativeProjChart`: the charts cover the relative
  `Proj`.
* `DCAG.RelativeProj.Situation.isQuasicoherent_moduleSheaf`: the sheaf `ℳ~` is quasi-coherent.
* `DCAG.RelativeProj.Situation.isQuasicoherent_twistSheaf`: the sheaves `𝒪(n)` are quasi-coherent.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.SheafOfModules
open scoped DCAG.GradedLocalization

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.RelativeProj.Situation

/-- The charts over the affine opens of the base cover the relative `Proj`. -/
theorem iSup_opensRange_relativeProjChart (s : Situation.{u}) :
    ⨆ W : s.base.affineOpens, (relativeProjChart s W).opensRange = ⊤ :=
  (chartData s).iSup_opensRange_chartι

section Twist

variable (s : Situation.{u}) (n : ℤ)

/-- The sheaf `𝒪(n)` on a chart is quasi-coherent. -/
instance isQuasicoherent_twistChart (W : s.base.affineOpens) :
    (twistChart s n W).IsQuasicoherent :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_isQuasicoherent
    (s.sectionRingGrading W.1)
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading (s.sectionRingGrading W.1) n)

/-- The twisting sheaf `𝒪(n)` on a relative `Proj` is quasi-coherent. -/
instance isQuasicoherent_twistSheaf : (twistSheaf s n).IsQuasicoherent :=
  (twistDirectedGlueData s n).isQuasicoherent_glued
    (iSup_opensRange_relativeProjChart s) fun W ↦ isQuasicoherent_twistChart s n W

end Twist

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- The sheaf of `ℳ(W)` on a chart is quasi-coherent. -/
instance isQuasicoherent_moduleChart (W : s.base.affineOpens) :
    (moduleChart ℳ W).IsQuasicoherent :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_isQuasicoherent
    (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)

/-- The sheaf `ℳ~` of a graded module on a relative `Proj` is quasi-coherent. -/
instance isQuasicoherent_moduleSheaf : (moduleSheaf ℳ).IsQuasicoherent :=
  (modulesDirectedGlueData ℳ).isQuasicoherent_glued
    (iSup_opensRange_relativeProjChart s) fun W ↦ isQuasicoherent_moduleChart ℳ W

end DCAG.RelativeProj.Situation

end
