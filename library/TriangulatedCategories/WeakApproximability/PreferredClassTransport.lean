/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.PreferredEquivalence.PreferredClass
import TriangulatedCategories.WeakApproximability.Characterizations
public import TriangulatedCategories.WeakApproximability.Transport

/-!
# The preferred equivalence class along triangulated equivalences

Membership in the preferred equivalence class of `t`-structures ([Nee24,
Definition 2.9 and Reminder 2.11], [LP26, §2.1.3]) is invariant under
triangulated equivalences, across Hom universes, for direct sums indexed by a fixed universe `w`.

## Main results

* `DCAG.WeakApproximability.inPreferredClass_transport`: the `t`-structure transported along
  an equivalence (`transportTStructure`) is in the preferred class.
* `DCAG.WeakApproximability.inPreferredClass_transport_symm`: the same along the inverse
  equivalence.

## References

* [Nee24, Definition 2.9, Reminder 2.11]
* [LP26, §2.1.3]
-/

public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (e : C ≌ D) [e.functor.Additive] [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ]
  [e.functor.IsTriangulated] [e.inverse.IsTriangulated]

omit [e.functor.Additive] in
/-- The image of `Coprod.{w}({G[n] : n ≥ n₀})` under a triangulated equivalence is
`Coprod.{w}({(eG)[n] : n ≥ n₀})`: an object `Y` of `D` lies in the second iff `e⁻¹ Y` lies in the
first. -/
theorem coprod_shiftTail_transport (G : C) (n₀ : ℤ) (Y : D) :
    Coprod.{w} (shiftTail (e.functor.obj G) n₀) Y ↔
      Coprod.{w} (shiftTail G n₀) (e.inverse.obj Y) := by
  constructor
  · intro h
    refine Coprod.map_obj e.inverse (fun Z hZ ↦ ?_) h
    obtain ⟨n, hn, ⟨i⟩⟩ := shiftTail_iff.mp hZ
    exact .of_mem _ (shiftTail_iff.mpr
      ⟨n, hn, ⟨e.inverse.mapIso i ≪≫ (e.inverse.commShiftIso n).app _ ≪≫
        ((shiftFunctor C n).mapIso (e.unitIso.app G)).symm⟩⟩)
  · intro h
    refine (Coprod.{w} _).prop_of_iso (e.counitIso.app Y) (Coprod.map_obj e.functor
      (fun Z hZ ↦ ?_) h)
    obtain ⟨n, hn, ⟨i⟩⟩ := shiftTail_iff.mp hZ
    exact .of_mem _ (shiftTail_iff.mpr
      ⟨n, hn, ⟨e.functor.mapIso i ≪≫ (e.functor.commShiftIso n).app G⟩⟩)

omit [e.inverse.IsTriangulated] in
/-- Neeman's equivalence of `t`-structures transports along a triangulated equivalence. -/
theorem tStructureEquivalent_transport {t₁ t₂ : TStructure C} (h : TStructureEquivalent t₁ t₂) :
    TStructureEquivalent (transportTStructure e t₁) (transportTStructure e t₂) := by
  obtain ⟨n, hn, h₁, h₂⟩ := tStructureEquivalent_iff.mp h
  refine tStructureEquivalent_iff.mpr ⟨n, hn, fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩ <;>
    rw [transportTStructure_le] at hY ⊢
  exacts [h₁ _ hY, h₂ _ hY]

/-- **The preferred class is invariant under triangulated equivalences**, across Hom
universes, for a fixed coproduct universe `w`. -/
theorem inPreferredClass_transport {t : TStructure C} (h : InPreferredClass.{w} t) :
    InPreferredClass.{w} (transportTStructure e t) := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := inPreferredClass_iff.mp h
  refine inPreferredClass_iff.mpr ⟨e.functor.obj G, transportTStructure e tG,
    (isCompactAb_functor_obj_iff e G).2 hGc,
    isZeroDetecting_functor_obj e hGg, ?_, tStructureEquivalent_transport e heq⟩
  funext Y
  apply propext
  rw [coprod_shiftTail_transport e G 0 Y]
  rw [transportTStructure_le, htG]

/-- The preferred class passes back along a triangulated equivalence `e : C ≌ D`. -/
theorem inPreferredClass_transport_symm {t : TStructure D} (h : InPreferredClass.{w} t) :
    InPreferredClass.{w} (transportTStructure e.symm t) := by
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  exact inPreferredClass_transport e.symm h

end DCAG.WeakApproximability
