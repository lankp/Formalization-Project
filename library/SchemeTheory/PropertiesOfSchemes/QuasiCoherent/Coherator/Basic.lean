/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck

/-!
# The coherator, and limits and injectives of quasi-coherent modules

## Main results

* `AlgebraicGeometry.quasicoherentInclusion_isLeftAdjoint`: the inclusion of the quasi-coherent
  modules has a right adjoint, the coherator.
* `AlgebraicGeometry.quasicoherentModules_hasLimitsOfSize`: the category of quasi-coherent modules
  has limits.
* `AlgebraicGeometry.quasicoherentModules_enoughInjectives`: it has enough injectives.

## References

* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The inclusion of the quasi-coherent modules into all modules on a scheme has a right adjoint,
the coherator. -/
@[stacks 077P "coherator_adjoint", sga "6 II 3.2"]
theorem quasicoherentInclusion_isLeftAdjoint (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.IsLeftAdjoint :=
  have : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
    ⟨fun {_} _ ↦ preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι⟩
  isLeftAdjoint_of_preservesColimits_of_isSeparating.{u} (isSeparator_separator _) _

/-- The category of quasi-coherent modules on a scheme has limits. -/
@[stacks 077P "all_limits"]
instance quasicoherentModules_hasLimitsOfSize (X : Scheme.{u}) :
    HasLimitsOfSize.{u, u}
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  inferInstance

/-- The category of quasi-coherent modules on a scheme has enough injectives. -/
@[stacks 077P "enough_injectives", sga "6 II 3.1" "more general"]
instance quasicoherentModules_enoughInjectives (X : Scheme.{u}) :
    EnoughInjectives (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  inferInstance

end AlgebraicGeometry
