/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.Categories.Localization.LeftDerivedByResolutions

/-!
# Natural transformations from a derived functor which are given on complexes

Let `F` and `G` be functors on the derived category $D(A)$ and `U` a functor on complexes which is
invariant under homotopy.  Suppose that `F` and `G` are mapped to `U` on complexes, and that the map
of `G` is an isomorphism on a class of complexes through which every complex has a resolution.  Then
there is exactly one natural transformation $F \to G$ over `U`.

## Main results

* `DerivedCategory.existsUnique_natTrans_of_resolutions`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

/-- Let `α : F ⟶ U` and `β : G ⟶ U` be natural transformations on complexes, where `F` and `G` are
functors on the derived category and `U` is invariant under homotopy.  If every complex has a
resolution by a complex on which `β` is an isomorphism, then exactly one natural transformation
`τ : F ⟶ G` satisfies `τ ≫ β = α`.  The functor `G` is a left derived functor of `U` by AxiomMath's
`LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions`. -/
theorem existsUnique_natTrans_of_resolutions {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* B] (P : ObjectProperty (CochainComplex A ℤ))
    (hP : ∀ K, ∃ L, P L ∧ ∃ s : L ⟶ K, QuasiIso s) {F G : DerivedCategory A ⥤ B}
    {U : CochainComplex A ℤ ⥤ B} (V : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    (e : HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ V ≅ U)
    (α : DerivedCategory.Q ⋙ F ⟶ U) (β : DerivedCategory.Q ⋙ G ⟶ U)
    (hβ : ∀ K, P K → IsIso (β.app K)) :
    ∃! τ : F ⟶ G, ∀ K, τ.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let lift (H : DerivedCategory A ⥤ B) (γ : DerivedCategory.Q ⋙ H ⟶ U) :
      DerivedCategory.Qh ⋙ H ⟶ V := Quotient.natTransLift _
    (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).hom H ≫ γ ≫ e.inv)
  have hW (K : HomotopyCategory A (ComplexShape.up ℤ)) :
      ∃ (L : _) (_ : P L.as) (s : L ⟶ K), W s := by
    obtain ⟨L, hL, s, hs⟩ := hP K.as
    exact ⟨q.obj L, hL, q.map s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  have hiso (K : HomotopyCategory A (ComplexShape.up ℤ)) (hK : P K.as) :
      IsIso ((lift G β).app K) := by
    have := hβ K.as hK
    change IsIso (G.map ((DerivedCategory.quotientCompQhIso A).hom.app K.as) ≫
      β.app K.as ≫ e.inv.app K.as)
    infer_instance
  have hV {K L : HomotopyCategory A (ComplexShape.up ℤ)} (s : K ⟶ L) (hs : W s) (hK : P K.as)
      (hL : P L.as) : IsIso (V.map s) := by
    have := hiso K hK
    have := hiso L hL
    have : IsIso (DerivedCategory.Qh.map s) := Localization.inverts DerivedCategory.Qh W s hs
    have : IsIso ((DerivedCategory.Qh ⋙ G).map s) := inferInstanceAs (IsIso (G.map _))
    rw [← isIso_comp_left_iff ((lift G β).app K), ← (lift G β).naturality s]
    infer_instance
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions W
    (fun K ↦ P K.as) hW V hV DerivedCategory.Qh G (lift G β) hiso
  have compat (τ : F ⟶ G) (K : CochainComplex A ℤ) :
      τ.app (DerivedCategory.Qh.obj (q.obj K)) ≫ (lift G β).app (q.obj K) =
          (lift F α).app (q.obj K) ↔
        τ.app (DerivedCategory.Q.obj K) ≫ β.app K = α.app K := by
    change (τ.app _ ≫ (G.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
      β.app K ≫ e.inv.app K) = F.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
        α.app K ≫ e.inv.app K) ↔ _
    rw [← Category.assoc, ← τ.naturality, Category.assoc, cancel_epi, ← Category.assoc,
      cancel_mono]
  refine ⟨G.leftDerivedLift (lift G β) W F (lift F α), fun K ↦ (compat _ K).1
    (G.leftDerived_fac_app (lift G β) W F (lift F α) _), fun τ hτ ↦ ?_⟩
  refine G.leftDerived_ext (lift G β) W F _ _ ?_
  ext K
  exact ((compat τ K.as).2 (hτ K.as)).trans
    (G.leftDerived_fac_app (lift G β) W F (lift F α) _).symm

end DerivedCategory
