/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/ZeroNotInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# The zero module is not invertible

## Main definitions

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.tensorSheafUnitIso`: tensoring
  a module by the structure sheaf gives the module.

## Main results

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.isZero_unit_of_isZero_of_isInvertible`: an invertible
  module which is a zero object forces the structure sheaf to be a zero object.
* `DCAG.AlgebraicGeometry.ProjRepresentsF1.isEmpty_of_isZero_of_isInvertible`: a scheme carrying an
  invertible module which is a zero object is empty.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

variable {T : Scheme.{u}}

/-- Tensoring a module by the structure sheaf gives the module. -/
def tensorSheafUnitIso
    (L : SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf T.ringCatSheaf.2)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
        ⟨T.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ (T.presheaf) (forget₂ CommRingCat RingCat)
          (T.ringCatSheaf.2)⟩).obj (L))).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf
          T.ringCatSheaf.2)) ≅ L :=
  (DCAG.SheafOfModules.tensorLeftFunctorIsoTensorLeftSheafifyFunctor T.presheaf
      T.ringCatSheaf.2 L).app _ ≪≫
    (DCAG.SheafOfModules.TensorSheafification.sheafify T.presheaf T.ringCatSheaf.2).mapIso
      (MonoidalCategory.rightUnitor (C := PresheafOfModules
        (ringPresheaf T.presheaf)) L.val) ≪≫
    (DCAG.SheafOfModules.forgetSheafifyIso T.presheaf T.ringCatSheaf.2).app L

/-- An invertible module which is a zero object forces the structure sheaf to be a zero object. -/
theorem isZero_unit_of_isZero_of_isInvertible
    (L : SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf T.ringCatSheaf.2))
    (hinv : DCAG.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L)
    (hL : IsZero L) :
    IsZero (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf T.ringCatSheaf.2)) := by
  have h := (DCAG.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence T.presheaf
    T.ringCatSheaf.2 L).mp hinv
  have hz := hL.of_iso (tensorSheafUnitIso L)
  exact @IsZero.of_full_of_faithful_of_isZero _ _ _ _ _ h.full h.faithful _ hz

/-- A scheme carrying an invertible module which is a zero object is empty. -/
theorem isEmpty_of_isZero_of_isInvertible (T : Scheme.{u}) (L : T.Modules)
    (hinv : DCAG.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L)
    (hL : IsZero L) : IsEmpty T := by
  have : Subsingleton Γ(T, ⊤) :=
    _root_.DCAG.subsingleton_of_isZero (isZero_unit_of_isZero_of_isInvertible L hinv hL) (op ⊤)
  exact Scheme.isEmpty_of_one_eq_zero (Subsingleton.elim _ _)

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
