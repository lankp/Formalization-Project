/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Coherator/QuasiCoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicPro
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# The direct image and the coherator on quasi-coherent modules

The direct image along a quasi-compact and quasi-separated morphism of schemes preserves
quasi-coherent modules. The inclusion of the quasi-coherent modules into all `𝒪_X`-modules has a
right adjoint, the coherator.

## Main definitions

* `AlgebraicGeometry.quasicoherentPushforward`: the direct image on quasi-coherent modules.
* `AlgebraicGeometry.coherator`: the coherator.

## References

* [Stacks Project, Tag 08D6](https://stacks.math.columbia.edu/tag/08D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The direct image along a quasi-compact and quasi-separated morphism, on quasi-coherent modules.
-/
def quasicoherentPushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    Scheme.QuasicoherentModules X ⥤ Scheme.QuasicoherentModules Y :=
  ObjectProperty.lift (SheafOfModules.isQuasicoherent (R := Y.ringCatSheaf))
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙ Scheme.Modules.pushforward f)
    (fun M ↦ have := M.2; pushforward_isQuasicoherent f M.obj)

/-- The direct image on quasi-coherent modules is additive. -/
instance quasicoherentPushforward_additive {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] : (quasicoherentPushforward f).Additive where
  map_add {_ _ g h} := (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.map_injective
    ((Scheme.Modules.pushforward f).map_add (f := g.hom) (g := h.hom))

/-- The coherator of a scheme: the right adjoint of the inclusion of the quasi-coherent modules into
the `𝒪_X`-modules. -/
def coherator (X : Scheme.{u}) :
    X.Modules ⥤ Scheme.QuasicoherentModules X :=
  have := quasicoherentInclusion_isLeftAdjoint X
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.rightAdjoint

/-- The coherator is additive. -/
instance coherator_additive (X : Scheme.{u}) : (coherator X).Additive :=
  have := quasicoherentInclusion_isLeftAdjoint X
  (Adjunction.ofIsLeftAdjoint
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι).right_adjoint_additive

end AlgebraicGeometry

end
