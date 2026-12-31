/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates across adjunctions with invertible counit

In a square of four adjunctions in which two opposite ones have invertible counit, the mate of an
invertible two-square of left adjoints is invertible if the right adjoints commute up to some
isomorphism.

## Main results

* `CategoryTheory.isIso_mateEquiv_app_of_isIso_counit`: the mate is invertible at every object.
-/

public section

namespace CategoryTheory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
  {H : C ⥤ C'} {I : C' ⥤ C} {J : D ⥤ D'} {V : D' ⥤ D}

/-- Let `L ⊣ R`, `L' ⊣ R'`, `H ⊣ I` and `J ⊣ V` be adjunctions, the last two with invertible counit.
If `α : H ⋙ L' ⟶ L ⋙ J` is an isomorphism and `R ⋙ H ≅ J ⋙ R'`, then the mate of `α` is an
isomorphism. -/
theorem isIso_mateEquiv_app_of_isIso_counit (a : L ⊣ R) (b : L' ⊣ R') (h : H ⊣ I) (j : J ⊣ V)
    [IsIso h.counit] [IsIso j.counit] (α : TwoSquare H L L' J) [IsIso α]
    (e : R ⋙ H ≅ J ⋙ R') (A : D) :
    IsIso ((mateEquiv a b α).app A) := by
  set β := mateEquiv a b α with hβ
  have hδ : (mateEquiv j h β) = conjugateEquiv (a.comp j) (h.comp b) α :=
    iterated_mateEquiv_conjugateEquiv a b h j _
  have : IsIso (mateEquiv j h β) := by rw [hδ]; infer_instance
  have hJ : IsIso (J.map (j.unit.app A)) := by
    refine (isIso_comp_right_iff _ (j.counit.app (J.obj A))).mp ?_
    rw [j.left_triangle_components A]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  have : IsIso (H.map (R.map (j.unit.app A))) :=
    (NatIso.isIso_map_iff e (j.unit.app A)).mpr (R'.map_isIso (J.map (j.unit.app A)))
  have hfac : H.map (R.map (j.unit.app A)) ≫
      H.map ((mateEquiv j h β).app (J.obj A)) ≫ h.counit.app (R'.obj (J.obj A)) =
      β.app A := by
    rw [← H.map_comp_assoc, unit_mateEquiv j h β A, H.map_comp, Category.assoc]
    change H.map (h.unit.app (R.obj A)) ≫ H.map (I.map (β.app A)) ≫
      h.counit.app _ = _
    rw [h.counit_naturality (β.app A), ← Category.assoc]
    exact (congrArg (fun t ↦ t ≫ β.app A)
      (h.left_triangle_components (R.obj A))).trans (Category.id_comp _)
  rw [← hfac]
  infer_instance

end CategoryTheory

end
