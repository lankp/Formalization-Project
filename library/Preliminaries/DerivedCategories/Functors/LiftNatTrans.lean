/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances

/-!
# Natural transformations of functors on a derived category

A natural transformation between functors on the derived category `D(C)` is determined by its values
on complexes, and a transformation natural in complexes descends to `D(C)`; it commutes with the
shifts when the given one does.

## Main definitions

* `DerivedCategory.liftNatTrans`: the transformation induced by one natural in complexes.
* `DerivedCategory.liftNatIso`: the same for isomorphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace DerivedCategory

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* D]
  {F G : DerivedCategory C ⥤ D}

/-- The natural transformation of functors on `D(C)` induced by one that is natural in the
complexes. -/
def liftNatTrans (τ : Q ⋙ F ⟶ Q ⋙ G) : F ⟶ G :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (Q ⋙ F) (Q ⋙ G)
    F G τ

/-- At a complex `K`, the transformation of functors on `D(C)` induced by `τ` is the component of
`τ` at `K`. -/
@[simp]
lemma liftNatTrans_app_Q (τ : Q ⋙ F ⟶ Q ⋙ G) (K : CochainComplex C ℤ) :
    (liftNatTrans τ).app (Q.obj K) = τ.app K := by
  refine (Localization.liftNatTrans_app Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (Q ⋙ F) (Q ⋙ G) F G τ K).trans ?_
  simp

/-- The restriction to complexes of the transformation of functors on `D(C)` induced by `τ` is
`τ`. -/
lemma whiskerLeft_liftNatTrans (τ : Q ⋙ F ⟶ Q ⋙ G) :
    Functor.whiskerLeft Q (liftNatTrans τ) = τ :=
  NatTrans.ext (funext fun K ↦ liftNatTrans_app_Q τ K)

/-- Two natural transformations of functors on `D(C)` are equal if they agree on complexes. -/
lemma natTrans_ext_of_Q {σ τ : F ⟶ G} (h : ∀ K : CochainComplex C ℤ, σ.app (Q.obj K) =
    τ.app (Q.obj K)) : σ = τ :=
  Localization.natTrans_ext Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) h

/-- The natural isomorphism of functors on `D(C)` induced by one that is natural in the
complexes. -/
@[simps]
def liftNatIso (e : Q ⋙ F ≅ Q ⋙ G) : F ≅ G where
  hom := liftNatTrans e.hom
  inv := liftNatTrans e.inv
  hom_inv_id := natTrans_ext_of_Q fun K ↦ by simp
  inv_hom_id := natTrans_ext_of_Q fun K ↦ by simp

section Shift

variable [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ]

/-- The natural transformation `liftNatTrans τ` commutes with the shifts when `τ` does. -/
instance instCommShiftLiftNatTrans (τ : Q ⋙ F ⟶ Q ⋙ G) [NatTrans.CommShift τ ℤ] :
    NatTrans.CommShift (liftNatTrans τ) ℤ := by
  refine Localization.natTrans_commShift_of_whiskerLeft Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ ?_
  rw [whiskerLeft_liftNatTrans]
  infer_instance

end Shift

end DerivedCategory
