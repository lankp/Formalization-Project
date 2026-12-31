/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/FlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.RingTheory.Finiteness.Descent
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward

/-!
# The pullback of quasi-coherent modules

## Main definitions

* `AlgebraicGeometry.quasicoherentPullback`: the pullback functor `QCoh(𝒪_Y) ⥤ QCoh(𝒪_X)` of a
  morphism `f : X ⟶ Y` of schemes.
* `AlgebraicGeometry.quasicoherentPullbackPushforwardAdjunction`: for `f` quasi-compact and
  quasi-separated it is left adjoint to the pushforward.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 08D8](https://stacks.math.columbia.edu/tag/08D8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The pullback of quasi-coherent modules along a morphism of schemes. -/
def quasicoherentPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.QuasicoherentModules Y ⥤ Scheme.QuasicoherentModules X :=
  ObjectProperty.lift (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι ⋙ Scheme.Modules.pullback f)
    (fun M ↦ have := M.2
      AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback f M.obj)

/-- The pullback of quasi-coherent modules along a quasi-compact and quasi-separated morphism is
left adjoint to the pushforward. -/
def quasicoherentPullbackPushforwardAdjunction {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    quasicoherentPullback f ⊣ quasicoherentPushforward f :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).restrictFullyFaithful
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).fullyFaithfulι
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).fullyFaithfulι
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).liftCompιIso _ _).symm
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).liftCompιIso _ _).symm

/-- The pullback of quasi-coherent modules is additive. -/
instance quasicoherentPullback_additive {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] : (quasicoherentPullback f).Additive :=
  (quasicoherentPullbackPushforwardAdjunction f).left_adjoint_additive

/-- The pullback of modules along a morphism of schemes is right exact. -/
theorem preservesFiniteColimits_modulesPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (Scheme.Modules.pullback f) := by
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback f) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  infer_instance

end AlgebraicGeometry
