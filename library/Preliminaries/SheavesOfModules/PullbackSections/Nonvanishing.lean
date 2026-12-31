/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackSections/Nonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Preliminaries.SheavesOfModules.NonvanishingPullback.Algebra
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula

/-!
# Inverse images of global sections

## Main definitions

* `DCAG.SheafOfModules.modulePullbackSection`: the inverse image `f^* s` of a global section `s` of
  `L`, a global section of `f^* L`.

## Main results

* `DCAG.SheafOfModules.modulePullbackSection_eval_top`: the value of `f^* s` over the whole space is
  the image of `s` under the unit of `f^* ⊣ f_*`.
* `DCAG.SheafOfModules.preimage_nonvanishingLocus`: the set where `f^* s` does not vanish is the
  inverse image of that where `s` does not vanish.

## References

* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
open DCAG.RingedSpace (structureRingSheaf pullbackUnit pullbackStalkFormula)
open scoped TensorProduct

universe u

namespace DCAG.SheafOfModules

variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  (L : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace))

/-- The inverse image `f^* s` of a global section `s` of `L`, a global section of `f^* L`. -/
noncomputable def modulePullbackSection (s : L.sections) :
    ((modulePullback f.toShHom).obj L).sections :=
  ((modulePullback f.toShHom).obj L).val.sectionsMk
    (fun U ↦ ((modulePullback f.toShHom).obj L).val.map
      (homOfLE (le_top : U.unop ≤ ⊤)).op
      (pullbackUnit f.toShHom L (op ⊤) (s.eval (op ⊤))))
    (by
      intro U V g
      rw (transparency := .default)
        [← ((modulePullback f.toShHom).obj L).val.map_comp_apply]
      congr 2)

/-- The value of `f^* s` over the whole space is the image of `s` under the unit of `f^* ⊣ f_*`. -/
theorem modulePullbackSection_eval_top (s : L.sections) :
    (modulePullbackSection f L s).eval (op ⊤) =
      pullbackUnit f.toShHom L (op ⊤) (s.eval (op ⊤)) := by
  change ((modulePullback f.toShHom).obj L).val.map
      (homOfLE (le_top : (⊤ : Opens Y.carrier) ≤ ⊤)).op
      (pullbackUnit f.toShHom L (op ⊤) (s.eval (op ⊤))) = _
  rw [show (homOfLE (le_top : (⊤ : Opens Y.carrier) ≤ ⊤)).op =
      𝟙 (op (⊤ : Opens Y.carrier)) from Subsingleton.elim _ _,
    ((modulePullback f.toShHom).obj L).val.map_id]
  rfl

/-- The set where `f^* s` does not vanish is the inverse image of that where `s` does not vanish. -/
@[stacks 0H78]
theorem preimage_nonvanishingLocus (s : L.sections) :
    f.base ⁻¹' nonvanishingLocus (X := X.toRingedSpace) L s =
      nonvanishingLocus (X := Y.toRingedSpace)
        ((modulePullback f.toShHom).obj L) (modulePullbackSection f L s) := by
  ext y
  let _ : Algebra (ringStalk X.toRingedSpace (f.base y)) (ringStalk Y.toRingedSpace y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (ringStalk X.toRingedSpace (f.base y))
      (ringStalk Y.toRingedSpace y)) := f.prop y
  obtain ⟨e, he⟩ := pullbackStalkFormula f.toShHom L y
  have hunit : e (grpGerm Y.toRingedSpace ((modulePullback f.toShHom).obj L).val y ⊤
        (Opens.mem_top y) ((modulePullbackSection f L s).eval (op ⊤))) =
      (1 : ringStalk Y.toRingedSpace y) ⊗ₜ[ringStalk X.toRingedSpace (f.base y)]
        grpGerm X.toRingedSpace L.val (f.base y) ⊤ (Opens.mem_top _) (s.eval (op ⊤)) := by
    rw [modulePullbackSection_eval_top]
    exact he ⊤ (Opens.mem_top _) (s.eval (op ⊤))
  simp only [Set.mem_preimage, nonvanishingLocus, Set.mem_ofPred_eq]
  refine not_congr (Iff.trans (DCAG.NonvanishingPullback.mem_maximalIdeal_smul_iff_one_tmul
    (A := ringStalk X.toRingedSpace (f.base y)) (B := ringStalk Y.toRingedSpace y)
    (M := grpStalk X.toRingedSpace L.val (f.base y)) _) ?_)
  rw [← hunit]
  exact (DCAG.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv
    (IsLocalRing.maximalIdeal (ringStalk Y.toRingedSpace y)) e _).symm

end DCAG.SheafOfModules

end
