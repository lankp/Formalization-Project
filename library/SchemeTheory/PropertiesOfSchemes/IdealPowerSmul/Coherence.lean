/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Coherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.IdealSmul
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Quasi-coherent submodules of coherent modules

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerSmul.isCoherent_of_isQuasicoherent_submodule`: a quasi-coherent
  submodule of a coherent module on a locally Noetherian scheme is coherent.
* `DCAG.AlgebraicGeometry.IdealPowerSmul.isFiniteType_of_finite_sections`: a quasi-coherent module
  whose sections over every affine open form a finite module is of finite type.
* `DCAG.AlgebraicGeometry.IdealPowerSmul.isCoherent_idealPowSmul`: the submodule `I ^ n • F` of a
  coherent module `F` is coherent.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentFinite
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerSmul

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A quasi-coherent module whose sections over every affine open form a finite module is of finite
type ([Stacks, Tag 01XZ]). -/
theorem isFiniteType_of_finite_sections (G : X.Modules) [G.IsQuasicoherent]
    (h : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(G, U.1)) : G.IsFiniteType :=
  isFiniteType_of_cover_isFiniteTildeOn G (fun U : X.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top X) (fun U ↦ U.2) fun U ↦
      have := h U
      isFiniteTildeOn_of_finite_specModule G U.1 U.2
        (Module.Finite.equiv (specSectionsEquiv G U.2).symm)

/-- A quasi-coherent submodule of a coherent module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_of_isQuasicoherent_submodule [IsLocallyNoetherian X] (F : X.Modules)
    [hF : F.IsCoherent] (G : F.Submodule) (hG : G.toSheafOfModules.IsQuasicoherent) :
    G.toSheafOfModules.IsCoherent := by
  have hFqc : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have hFft : F.IsFiniteType := hF.isFiniteType
  have := hG
  have hfin : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(G.toSheafOfModules, U.1) := by
    intro U
    have h1 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    have h2 : Module.Finite Γ(X, U.1) Γ(F, U.1) := finite_sections F U.2
    have h3 : Module.Finite Γ(X, U.1)
        ↥(show Submodule Γ(X, U.1) Γ(F, U.1) from G.toSubmodule.obj (op U.1)) := inferInstance
    exact h3
  have := isFiniteType_of_finite_sections G.toSheafOfModules hfin
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
    (F := G.toSheafOfModules)

/-- The submodule `I ^ n • F` of a coherent module `F` on a locally Noetherian scheme is coherent.
-/
theorem isCoherent_idealPowSmul [IsLocallyNoetherian X] (I : X.IdealSheafData) (n : ℕ)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsCoherent] :
    (idealPowSmul I n F).toSheafOfModules.IsCoherent :=
  isCoherent_of_isQuasicoherent_submodule F (idealPowSmul I n F)
    (isQuasicoherent_idealPowSmul I n F)

end DCAG.AlgebraicGeometry.IdealPowerSmul
