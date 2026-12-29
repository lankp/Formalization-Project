/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/ZeroNotInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-! # An invertible module which is a zero object forces the scheme to be empty
Tensoring by an invertible module is an equivalence, and tensoring it with the structure sheaf
returns the module itself, so a scheme carrying an invertible zero module has a trivial structure
sheaf and hence no points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

variable {T : Scheme.{u}}

/-- **Tensoring a module by the structure sheaf returns the module.** The tensor functor of `L`
evaluated at the unit sheaf of modules is the sheafification of `L.val ⊗ 𝒪`
(`DCAG.SheafOfModules.tensorLeftFunctorIsoTensorLeftSheafifyFunctor` identifies the sealed
sheafification of `sheafTensor` with `TensorSheafification.sheafify`), which the right unit
constraint of the presheaf tensor product identifies with the sheafification of `L.val`, and that
is `L` again because `L` is a sheaf. -/
public def zeroNotInvertible_tensorLeftFunctorObjUnitIso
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
        (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf T.presheaf)) L.val) ≪≫
    (DCAG.SheafOfModules.forgetSheafifyIso T.presheaf T.ringCatSheaf.2).app L

/-- **An invertible module which is a zero object forces the structure sheaf to be a zero
object.** Tensoring by `L` is an equivalence, hence faithful, and it carries the structure sheaf
to `L`, which is a zero object; a faithful functor sending an object to a zero object sends its
identity to the zero morphism, which forces the object itself to be a zero object. -/
public theorem zeroNotInvertible_isZero_unit
    (L : SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf T.ringCatSheaf.2))
    (hinv : DCAG.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L)
    (hL : IsZero L) :
    IsZero (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf T.presheaf T.ringCatSheaf.2)) := by
  have h := (DCAG.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence T.presheaf
    T.ringCatSheaf.2 L).mp hinv
  have hz := hL.of_iso (zeroNotInvertible_tensorLeftFunctorObjUnitIso L)
  exact @IsZero.of_full_of_faithful_of_isZero _ _ _ _ _ h.full h.faithful _ hz

/-- **A scheme carrying an invertible module which is a zero object is empty.** The structure
sheaf is then a zero object, so the unit of the ring of global sections vanishes. -/
public theorem isEmpty_of_isZero_of_isInvertible (T : Scheme.{u}) (L : T.Modules)
    (hinv : DCAG.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L)
    (hL : IsZero L) : IsEmpty T := by
  have : Subsingleton Γ(T, ⊤) :=
    _root_.DCAG.subsingleton_of_isZero (zeroNotInvertible_isZero_unit L hinv hL) (op ⊤)
  exact Scheme.isEmpty_of_one_eq_zero (Subsingleton.elim _ _)

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
