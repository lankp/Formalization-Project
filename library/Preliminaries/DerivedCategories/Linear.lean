/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Linear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Left derived functors of linear functors are linear

## Main results

* `CategoryTheory.Functor.linear_of_isLeftDerivedFunctor`: a left derived functor of an `R`-linear
  functor along an `R`-linear localization is `R`-linear.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Category

variable (R : Type*) [Semiring R] {C D H : Type*} [Category* C] [Category* D] [Category* H]
  [Preadditive C] [Preadditive D] [Preadditive H] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D] [CategoryTheory.Linear R H]

/-- Multiplication by `r`, as a natural transformation of a functor to an `R`-linear category. -/
@[simps]
def smulNatTrans (G : D ⥤ H) (r : R) : G ⟶ G where
  app X := r • 𝟙 (G.obj X)
  naturality X Y f := by simp

/-- The image under `G` of the multiplication by `r`, as a natural transformation of `G`. -/
@[simps]
def mapSmulNatTrans (G : D ⥤ H) (r : R) : G ⟶ G where
  app X := G.map (r • 𝟙 X)
  naturality X Y f := by
    rw [← G.map_comp, ← G.map_comp, Linear.smul_comp, Linear.comp_smul, id_comp, comp_id]

variable {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W] [L.Linear R]
  {F : C ⥤ H} [F.Linear R]

/-- A left derived functor of an `R`-linear functor along an `R`-linear localization is
`R`-linear. -/
theorem linear_of_isLeftDerivedFunctor (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α W] : LF.Linear R := by
  rw [linear_iff]
  intro X r
  have h := leftDerived_ext LF α W LF (mapSmulNatTrans R LF r) (smulNatTrans R LF r) (by
    ext Y
    simp only [comp_obj, NatTrans.comp_app, whiskerLeft_app, mapSmulNatTrans_app,
      smulNatTrans_app, Linear.smul_comp, id_comp]
    rw [← L.map_id, ← L.map_smul]
    have := α.naturality (r • 𝟙 Y)
    simp only [comp_obj, comp_map] at this
    rw [this, F.map_smul, F.map_id, Linear.comp_smul, comp_id])
  exact congrArg (fun τ : LF ⟶ LF ↦ τ.app X) h

end CategoryTheory.Functor
