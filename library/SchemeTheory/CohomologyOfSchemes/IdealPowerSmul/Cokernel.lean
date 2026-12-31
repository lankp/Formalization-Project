/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Cokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.IdealSmul
public import SchemeTheory.CohomologyOfSchemes.IntegralReduction.Transport

/-!
# The quotient of a module by a power of an ideal

Let `I` be a quasi-coherent ideal and `F` a quasi-coherent module.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerSmul.idealPowSmulModule`,
  `DCAG.AlgebraicGeometry.IdealPowerSmul.idealPowSmulHom`: the module `I ^ n F` and its inclusion
  into `F`.

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerSmul.notMem_supp_cokernel`: a point with a neighbourhood on
  which `I` is the unit ideal is not in the support of `F / I ^ n F`.

## References

* [Stacks Project, Tag 01YD](https://stacks.math.columbia.edu/tag/01YD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.GabberColimit

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerSmul

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsQuasicoherent]

/-- The module `I ^ n F`. -/
def idealPowSmulModule : X.Modules :=
  compatibleModule F (idealPowFamily I n F) (isCompatible_idealPowFamily I n F)

/-- The inclusion of `I ^ n F` into `F`. -/
def idealPowSmulHom : idealPowSmulModule I n F ⟶ F :=
  (idealPowSmul I n F).ι

/-- A point with a neighbourhood on which `I` is the unit ideal is not in the support of `F / I ^ n
F`. -/
theorem notMem_supp_cokernel {U : X.Opens} (x : X) (hxU : x ∈ U)
    (hU : ∀ W : X.affineOpens, W.1 ≤ U → I.ideal W = ⊤) :
    x ∉ SheafOfModules.supp (cokernel (idealPowSmulHom I n F)) := by
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (idealPowSmulHom I n F)) :=
    IntegralReduction.isIso_restrictFunctor_map_of_forall_app _ U fun V hV =>
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun s => ⟨⟨s,
        (localSections_idealPowFamily_eq_top I n F fun W hW => hU W (hW.trans hV)).ge
          Submodule.mem_top⟩, rfl⟩⟩
  exact CoherentDevissage.notMem_supp_cokernel_of_isIso_restrict _ U x hxU

end DCAG.AlgebraicGeometry.IdealPowerSmul

end
