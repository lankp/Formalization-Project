/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackQuasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpaceGlobalPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly

/-!
# The pullback of quasi-coherent modules

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentPullbackOfIsEtale`: the pullback functor of quasi-coherent
  modules along an étale morphism.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_presentation`: the pullback of a
  module with a global presentation is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isFinitePresentation`: the
  pullback of a module of finite presentation is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isEtale`: the pullback of a
  quasi-coherent module along an étale morphism is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_comp_chartToSpace_of_isAffine`: the
  pullback of a quasi-coherent module along the composition of a morphism to an affine étale chart
  with the chart is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_affineChartFactorization`: the
  pullback of a quasi-coherent module along a morphism that factors through an affine étale chart is
  quasi-coherent.

## References

* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (inverseImageModules)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### Pullback of quasi-coherent modules -/

/-- The pullback of a module with a global presentation is quasi-coherent. -/
@[stacks 03GA "the pullback of a module with a global presentation is quasi-coherent"]
theorem isQuasicoherentOnSite_modulePullback_of_presentation (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (P : F.Presentation) :
    ((modulePullback B S hS f).obj F).IsQuasicoherentOnSite :=
  DCAG.Sheaves.Quasicoherence.isQuasicoherentOnSite_pullbackModules_of_presentation
    (smallEtaleRingedToposModulesHom B S hS f) P

/-- The pullback of a module of finite presentation is quasi-coherent. -/
@[stacks 03GA "the pullback of a module of finite presentation is quasi-coherent"]
theorem isQuasicoherentOnSite_modulePullback_of_isFinitePresentation (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (hF : F.IsFinitePresentation) :
    ((modulePullback B S hS f).obj F).IsQuasicoherentOnSite := by
  let F' : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Y).O) := F
  have hF' : F'.IsFinitePresentation := hF
  have hfp : ((modulePullback B S hS f).obj F).IsFinitePresentation :=
    DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules
      (smallEtaleRingedToposModulesHom B S hS f) F'
  exact DCAG.SheafOfModules.isQuasicoherentOnSite_of_quasicoherentData
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((modulePullback B S hS f).obj F)).choose

/-- The pullback of a quasi-coherent module along an étale morphism is quasi-coherent. -/
@[stacks 03GA "the pullback functor preserves quasi-coherence along an étale morphism"]
theorem isQuasicoherentOnSite_modulePullback_of_isEtale (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (F : Modules.{u, u} B S hS Y.1 Y.2)
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS f).obj F).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackIsoEtaleModulePullback B S hS f hf).app F).symm
    (isQuasicoherentOnSite_etaleModulePullback B S hS f hf F hF)

/-- The pullback functor of quasi-coherent modules along an étale morphism. -/
@[stacks 03GA "the induced functor on quasi-coherent modules, along an étale morphism"]
noncomputable def quasicoherentPullbackOfIsEtale (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 ⥤
      QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ modulePullback B S hS f)
    fun F ↦ isQuasicoherentOnSite_modulePullback_of_isEtale B S hS f hf F.obj F.property

/-! ### The case of a morphism factoring through an affine étale chart of the target -/

/-- The pullback of a quasi-coherent module along the composition of a morphism to an affine étale
chart with the chart is quasi-coherent. -/
theorem isQuasicoherentOnSite_modulePullback_comp_chartToSpace_of_isAffine
    (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (k : X ⟶ chartSpace B S hS Y V) (F : Modules.{u, u} B S hS Y.1 Y.2)
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS (k ≫ chartToSpace B S hS Y V)).obj F).IsQuasicoherentOnSite := by
  obtain ⟨P⟩ :=
    nonempty_presentation_modulePullback_chartToSpace_of_isAffine B S hS Y F hF V hV
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackCompIso B S hS k (chartToSpace B S hS Y V)).app F)
    (isQuasicoherentOnSite_modulePullback_of_presentation B S hS k _ P)

/-- The pullback of a quasi-coherent module along a morphism that factors through an affine étale
chart is quasi-coherent. -/
@[stacks 03GA "the pullback along a morphism factoring through an affine chart of the target"]
theorem isQuasicoherentOnSite_modulePullback_of_affineChartFactorization (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (k : X ⟶ chartSpace B S hS Y V) (hk : f = k ≫ chartToSpace B S hS Y V)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS f).obj F).IsQuasicoherentOnSite := by
  subst hk
  exact isQuasicoherentOnSite_modulePullback_comp_chartToSpace_of_isAffine B S hS V hV k F hF

end AlgebraicGeometry.Space

end
