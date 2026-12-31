/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/ReconstructionGlueData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.Colimits

/-!
# The unit of restriction and pushforward along an open immersion

## Main results

* `AlgebraicGeometry.ReconstructionGlue.isIso_restrictAdjunctionUnit_app`: it is invertible on the
  sections over an open contained in the image of the open immersion.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules
universe u

namespace AlgebraicGeometry.ReconstructionGlue

/-! ### Linear equivalences from invertibility on one open -/

section Sections

variable {S : Scheme.{u}}

/-- **The unit of the restriction–pushforward adjunction is invertible on the sections over an
open contained in the image of the open immersion.**  On sections the unit is the restriction map
from `W` to `j (j⁻¹ W)` (`AlgebraicGeometry.Scheme.Modules.restrictAdjunction_unit_app_app`), and
for `W` inside the image of `j` those two opens are equal, so the map is the image under the
presheaf of an `eqToHom`. -/
theorem isIso_restrictAdjunctionUnit_app {Z : Scheme.{u}} (j : Z ⟶ S) [IsOpenImmersion j]
    (N : S.Modules) (W : S.Opens) (hW : W ≤ j.opensRange) :
    IsIso (((Scheme.Modules.restrictAdjunction j).unit.app N).app W) := by
  have hWeq : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have h2 : homOfLE (j.image_preimage_le W) = eqToHom hWeq := rfl
  rw [h2, eqToHom_op]
  exact CategoryTheory.Functor.map_isIso _ _

end Sections

end AlgebraicGeometry.ReconstructionGlue

end
