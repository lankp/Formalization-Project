/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.Categories.Localization.LeftDerivedByResolutions

/-!
# Uniqueness of left derived functors computed by resolutions

Let $F$ and $G$ be functors on a localization with comparisons to a functor $U$ that are invertible
on a class of objects resolving every object.  Then there is exactly one isomorphism $F \cong G$
compatible with the comparisons.

## Main results

* `CategoryTheory.LeftDerivedByResolutions.existsUnique_iso_of_resolutions`: for a localization with
  a calculus of right fractions.
* `CategoryTheory.LeftDerivedByResolutions.existsUnique_iso_of_cochainComplex_resolutions`: for the
  derived category of an abelian category, with the resolving class given on cochain complexes.
-/

public section

open CategoryTheory

namespace CategoryTheory.LeftDerivedByResolutions

/-- Let `F` and `G` be functors on the localization of `C` at `W`, with comparisons `α` and `β` to a
functor `U` on `C` that are invertible on a class `P` resolving every object.  Then exactly one
isomorphism `F ≅ G` is compatible with `α` and `β`. -/
theorem existsUnique_iso_of_resolutions
    {C D H : Type*} [Category C] [Category D] [Category H]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    (P : ObjectProperty C)
    (hP : ∀ Z, ∃ Y, P Y ∧ ∃ s : Y ⟶ Z, W s)
    (L : C ⥤ D) [L.IsLocalization W] (F G : D ⥤ H) (U : C ⥤ H)
    (α : L ⋙ F ⟶ U) (β : L ⋙ G ⟶ U)
    (hα : ∀ Z, P Z → IsIso (α.app Z))
    (hβ : ∀ Z, P Z → IsIso (β.app Z)) :
    ∃! e : F ≅ G, ∀ Z, e.hom.app (L.obj Z) ≫ β.app Z = α.app Z := by
  have hU : ∀ {Z W' : C} (s : Z ⟶ W'), W s → P Z → P W' → IsIso (U.map s) := by
    intro Z W' s hs hZ hW'
    have := hα Z hZ
    have := hα W' hW'
    have : IsIso (L.map s) := Localization.inverts L W s hs
    have : IsIso ((L ⋙ F).map s) := by
      change IsIso (F.map (L.map s)); infer_instance
    rw [← isIso_comp_left_iff (α.app Z), ← α.naturality s]
    infer_instance
  have hP' : ∀ Z, ∃ (Y : C) (_ : P Y) (s : Y ⟶ Z), W s := fun Z ↦
    (hP Z).imp fun _ ⟨hY, h⟩ ↦ ⟨hY, h⟩
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    W P hP' U hU L F α hα
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    W P hP' U hU L G β hβ
  refine ⟨Functor.leftDerivedNatIso F G α β W (Iso.refl U), fun Z ↦ ?_, ?_⟩
  · exact (Functor.leftDerivedNatTrans_app F G α β W (𝟙 U) Z).trans (Category.comp_id _)
  · refine fun e' he' ↦ Iso.ext <| G.leftDerived_ext β W F _ _ ?_
    ext Z
    exact (he' Z).trans
      ((Functor.leftDerivedNatTrans_app F G α β W (𝟙 U) Z).trans (Category.comp_id _)).symm

section DerivedCategory

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [Category B]
  {U : CochainComplex A ℤ ⥤ B} {Uh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B}
  (uIso : HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ Uh ≅ U)

/-- The transformation out of `Qh ⋙ H` that a transformation out of `Q ⋙ H` induces. -/
private noncomputable def homotopyLift (H : DerivedCategory A ⥤ B) (γ : DerivedCategory.Q ⋙ H ⟶ U) :
    DerivedCategory.Qh ⋙ H ⟶ Uh :=
  Quotient.natTransLift _
    (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).hom H ≫ γ ≫ uIso.inv)

/-- The components of the induced transformation. -/
private lemma homotopyLift_app (H : DerivedCategory A ⥤ B) (γ : DerivedCategory.Q ⋙ H ⟶ U)
    (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (homotopyLift uIso H γ).app K =
      H.map ((DerivedCategory.quotientCompQhIso A).hom.app K.as) ≫
        γ.app K.as ≫ uIso.inv.app K.as :=
  rfl

/-- Compatibility on the homotopy category is compatibility on complexes. -/
private lemma homotopyLift_compatible_iff {F G : DerivedCategory A ⥤ B}
    (α : DerivedCategory.Q ⋙ F ⟶ U) (β : DerivedCategory.Q ⋙ G ⟶ U) (e : F ≅ G) :
    (∀ K, e.hom.app (DerivedCategory.Qh.obj K) ≫ (homotopyLift uIso G β).app K =
        (homotopyLift uIso F α).app K) ↔
      ∀ K, e.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hc (K : CochainComplex A ℤ) :
      (e.hom.app (DerivedCategory.Qh.obj (q.obj K)) ≫ (homotopyLift uIso G β).app (q.obj K) =
          (homotopyLift uIso F α).app (q.obj K)) ↔
        e.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
    change (e.hom.app _ ≫ (G.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
      β.app K ≫ uIso.inv.app K) =
        F.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
          α.app K ≫ uIso.inv.app K) ↔ _
    rw [← Category.assoc, ← e.hom.naturality, Category.assoc, cancel_epi, ← Category.assoc,
      cancel_mono]
  exact ⟨fun h K ↦ (hc K).1 (h (q.obj K)), fun h K ↦ (hc K.as).2 (h K.as)⟩

include uIso in
/-- Let `F` and `G` be functors on the derived category of `A`, with comparisons `α` and `β` to a
functor `U` on cochain complexes that factors through the homotopy category.  If `α` and `β` are
invertible on a class of complexes resolving every complex, then exactly one isomorphism `F ≅ G` is
compatible with them. -/
theorem existsUnique_iso_of_cochainComplex_resolutions
    (P : ObjectProperty (CochainComplex A ℤ))
    (hP : ∀ K, ∃ L, P L ∧ ∃ s : L ⟶ K, QuasiIso s) (F G : DerivedCategory A ⥤ B)
    (α : DerivedCategory.Q ⋙ F ⟶ U) (β : DerivedCategory.Q ⋙ G ⟶ U)
    (hα : ∀ K, P K → IsIso (α.app K)) (hβ : ∀ K, P K → IsIso (β.app K)) :
    ∃! e : F ≅ G, ∀ K, e.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
  have hPh (K : HomotopyCategory A (ComplexShape.up ℤ)) :
      ∃ L, P L.as ∧ ∃ s : L ⟶ K, HomotopyCategory.quasiIso A (ComplexShape.up ℤ) s := by
    obtain ⟨L, hL, s, hs⟩ := hP K.as
    exact ⟨(HomotopyCategory.quotient A _).obj L, hL, (HomotopyCategory.quotient A _).map s,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  have hlift (H : DerivedCategory A ⥤ B) (γ : DerivedCategory.Q ⋙ H ⟶ U)
      (hγ : ∀ K, P K → IsIso (γ.app K)) (K : HomotopyCategory A (ComplexShape.up ℤ))
      (hK : P K.as) : IsIso ((homotopyLift uIso H γ).app K) := by
    have := hγ K.as hK
    change IsIso (H.map ((DerivedCategory.quotientCompQhIso A).hom.app K.as) ≫
      γ.app K.as ≫ uIso.inv.app K.as)
    infer_instance
  obtain ⟨e, he, hu⟩ := existsUnique_iso_of_resolutions
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (fun K ↦ P K.as) hPh
    DerivedCategory.Qh F G Uh (homotopyLift uIso F α) (homotopyLift uIso G β)
    (hlift F α hα) (hlift G β hβ)
  exact ⟨e, (homotopyLift_compatible_iff uIso α β e).1 he,
    fun e' he' ↦ hu e' ((homotopyLift_compatible_iff uIso α β e').2 he')⟩

end DerivedCategory

end CategoryTheory.LeftDerivedByResolutions

end
