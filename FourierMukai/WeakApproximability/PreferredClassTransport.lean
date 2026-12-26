/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.PreferredEquivalence.PreferredClass
import FourierMukai.WeakApproximability.Transport

/-!
# The preferred equivalence class along triangulated equivalences

Membership in the preferred equivalence class of `t`-structures (Neeman, *Strong generators in
`D^perf(X)` and `D^b_coh(X)`*, Definition 2.9 and Remark 2.11; [LP26, §2.1.3]) is invariant under
triangulated equivalences, across Hom universes, for direct sums indexed by a fixed universe `w`.

## Main results

* `FourierMukai.WeakApproximability.inPreferredClass_transport`: the `t`-structure transported along
  an equivalence (`transportTStructure`) is in the preferred class.
* `FourierMukai.WeakApproximability.inPreferredClass_transport_symm`: the same along the inverse
  equivalence.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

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
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) e.functor := fun _ =>
    e.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) e.inverse := fun _ =>
    e.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  constructor
  · intro h
    refine Coprod.map_obj e.inverse (fun Z hZ => ?_) h
    obtain ⟨n, hn, ⟨i⟩⟩ := hZ
    exact .of_mem _ ⟨n, hn, ⟨e.inverse.mapIso i ≪≫ (e.inverse.commShiftIso n).app _ ≪≫
      ((shiftFunctor C n).mapIso (e.unitIso.app G)).symm⟩⟩
  · intro h
    refine (Coprod.{w} _).prop_of_iso (e.counitIso.app Y) (Coprod.map_obj e.functor
      (fun Z hZ => ?_) h)
    obtain ⟨n, hn, ⟨i⟩⟩ := hZ
    exact .of_mem _ ⟨n, hn, ⟨e.functor.mapIso i ≪≫ (e.functor.commShiftIso n).app G⟩⟩

omit [e.inverse.IsTriangulated] in
/-- Neeman's equivalence of `t`-structures transports along a triangulated equivalence. -/
theorem tStructureEquivalent_transport {t₁ t₂ : TStructure C} (h : TStructureEquivalent t₁ t₂) :
    TStructureEquivalent (transportTStructure e t₁) (transportTStructure e t₂) := by
  obtain ⟨n, hn, h₁, h₂⟩ := h
  exact ⟨n, hn, fun Y hY => h₁ _ hY, fun Y hY => h₂ _ hY⟩

/-- **The preferred class is invariant under triangulated equivalences**, across Hom
universes, for a fixed coproduct universe `w`. -/
theorem inPreferredClass_transport {t : TStructure C} (h : InPreferredClass.{w} t) :
    InPreferredClass.{w} (transportTStructure e t) := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := h
  refine ⟨e.functor.obj G, transportTStructure e tG, (isCompactAb_functor_obj_iff e G).2 hGc,
    isZeroDetecting_functor_obj e hGg, ?_, tStructureEquivalent_transport e heq⟩
  funext Y
  apply propext
  rw [coprod_shiftTail_transport e G 0 Y]
  exact Iff.of_eq (congrFun htG (e.inverse.obj Y))

/-- The preferred class passes back along a triangulated equivalence `e : C ≌ D`. -/
theorem inPreferredClass_transport_symm {t : TStructure D} (h : InPreferredClass.{w} t) :
    InPreferredClass.{w} (transportTStructure e.symm t) := by
  let : e.symm.functor.CommShift ℤ := inferInstanceAs (e.inverse.CommShift ℤ)
  let : e.symm.inverse.CommShift ℤ := inferInstanceAs (e.functor.CommShift ℤ)
  have : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  have : e.symm.functor.IsTriangulated := inferInstanceAs e.inverse.IsTriangulated
  have : e.symm.inverse.IsTriangulated := inferInstanceAs e.functor.IsTriangulated
  exact inPreferredClass_transport e.symm h

end FourierMukai.WeakApproximability

#print axioms FourierMukai.WeakApproximability.inPreferredClass_transport
