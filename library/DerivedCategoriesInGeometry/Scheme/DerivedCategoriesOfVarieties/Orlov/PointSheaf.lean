/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PointSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperCoherent

/-!
# The stalks of the residue-field skyscraper at a closed point

Let `X` be a scheme and `x` a closed point of `X`. The stalk of the skyscraper sheaf `𝒪_x` with
value `κ(x)` is nonzero at `x` and vanishes at every other point.

-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

/-! ### Support -/

section Support

variable (X : Scheme.{u}) (x : X)

/-- A point lies in the support of a sheaf of `𝒪_X`-modules exactly when the stalk there is
nonzero. -/
theorem mem_supp_iff_not_isZero_stalkFunctor (M : X.Modules) (y : X) :
    y ∈ SheafOfModules.supp M ↔
      ¬ IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj M) := by
  refine (SheafOfModules.mem_supp_iff_nontrivial_stalk (R := X.ringCatSheaf) M y).trans ?_
  refine Iff.trans ?_ (not_congr (SheafOfModules.isZero_stalkFunctor_obj_iff
    X.ringCatSheaf y M).symm)
  rw [AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- The stalk of the residue-field skyscraper at `x` is `κ(x)`, which is nonzero. -/
theorem not_isZero_stalkFunctor_residueFieldSkyscraperSheaf :
    ¬ IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj
      (residueFieldSkyscraperSheaf X x)) := fun h ↦
  not_subsingleton (IsLocalRing.maximalIdeal
    (ToType (DCAG.StalkRingComparison.stalkRing X x))).ResidueField
    (ModuleCat.subsingleton_of_isZero (h.of_iso (SheafOfModules.skyscraperStalkIsoObj
      X.ringCatSheaf x (residueFieldStalkModule X x)).symm))

/-- The stalk of the residue-field skyscraper at a closed point `x` vanishes away from `x`. -/
theorem isZero_stalkFunctor_residueFieldSkyscraperSheaf_of_ne (hx : IsClosed ({x} : Set X))
    {y : X} (hy : y ≠ x) :
    IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj
      (residueFieldSkyscraperSheaf X x)) := by
  rw [SheafOfModules.isZero_stalkFunctor_obj_iff, AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (residueFieldSkyscraperSheaf X x).val.presheaf y, t = 0 by rw [this a, this b]
  intro t
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (residueFieldSkyscraperSheaf X x).val.presheaf (x := y) t
  let V : Opens X := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hyW : y ∈ U ⊓ V := ⟨hyU, hy⟩
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : U ⊓ V ≤ U)) y hyW s]
  have hsub : Subsingleton ((residueFieldSkyscraperSheaf X x).val.presheaf.obj (op (U ⊓ V))) :=
    ⟨fun f g ↦ funext fun h ↦ (h.down.2 rfl).elim⟩
  rw [Subsingleton.elim ((residueFieldSkyscraperSheaf X x).val.presheaf.map
    (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) 0, map_zero]

end Support

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov
