/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/SupportedSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.SupportedSections
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Quasi-coherence of the sections supported in a closed subset

## Main results

* `AlgebraicGeometry.supportedSectionsSubmodule_isQuasicoherent`: for a closed subset with
  retrocompact complement, the sections of a quasi-coherent module supported in it form a
  quasi-coherent module ([Stacks, Tag 07ZP]).

## References

* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

/-- The complement of a closed subset, as an open. -/
private noncomputable def complementOpen {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩

/-- Let `Z` be a closed subset with retrocompact complement. The submodule of the sections of a
quasi-coherent module supported in `Z` is quasi-coherent ([Stacks, Tag 07ZP]). -/
@[stacks 07ZP "supported_sections_is_quasicoherent"]
theorem supportedSectionsSubmodule_isQuasicoherent {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) (hZc : IsRetrocompact Zᶜ) (F : X.Modules) [F.IsQuasicoherent] :
    (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z
      F).toSheafOfModules.IsQuasicoherent := by
  let j := (complementOpen Z hZ).ι
  let g : F ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.restrictFunctor j).obj F) :=
    (Scheme.Modules.restrictAdjunction j).unit.app F
  have : QuasiCompact j := quasiCompact_iff_isSpectralMap.mpr
    ((IsRetrocompact_iff_isSpectralMap_subtypeVal).mp hZc)
  have : ((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.restrictFunctor j).obj F)).IsQuasicoherent :=
    AlgebraicGeometry.pushforward_isQuasicoherent j ((Scheme.Modules.restrictFunctor j).obj F)
  have h : AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z F =
      DCAG.AlgebraicGeometry.RegularIdealSheaf.kernelSubmodule g :=
    SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext (fun U ↦
      Submodule.ext fun s ↦ supported_iff_restrict_eq_zero Z hZ F U.unop s))
  rw [h]
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (AlgebraicGeometry.SheafOfModules.Submodule.kernelIso g).symm
      (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel g)

end AlgebraicGeometry
