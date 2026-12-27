/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The commutation with shifts of a restricted functor

## Main results

* `CategoryTheory.Functor.CommShift.map_ofComp_hom_app_comp`: the characterization of Mathlib's
  `CategoryTheory.Functor.CommShift.ofComp`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory

/-- Let $F$ be a lift of `H` through the fully faithful functor `G`.  The commutation of `F` with
shifts which is induced from the ones of `G` and `H` is determined by its image under `G`. -/
theorem CategoryTheory.Functor.CommShift.map_ofComp_hom_app_comp {C D E : Type*} [Category C]
    [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : F ⋙ G ≅ H) [G.Full]
    [G.Faithful] {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A]
    [G.CommShift A] [H.CommShift A] [c : F.CommShift A] (hc : c = Functor.CommShift.ofComp e A)
    (X : C) (a : A) :
    G.map ((F.commShiftIso a).hom.app X) ≫ (G.commShiftIso a).hom.app (F.obj X) =
      e.hom.app _ ≫ (H.commShiftIso a).hom.app X ≫ (e.inv.app X)⟦a⟧' := by
  subst hc
  refine (congrArg (· ≫ _) (Functor.CommShift.OfComp.map_iso_hom_app e a X)).trans ?_
  simp

