/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/IdealSheafFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop

/-!
# The submodule `I · 𝒪_X` of the structure sheaf
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- The submodule `I · 𝒪_X` is the kernel of `𝒪_X ⟶ ι_* 𝒪_{V(I)}`. -/
lemma idealPowerMultiple_unit_eq_kernel {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealPowerMultiple I 1 (SheafOfModules.unit X.ringCatSheaf) =
      kernelSubmodule
        (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom) := by
  set O := SheafOfModules.unit X.ringCatSheaf
  set P := idealPowerMultiple I 1 O
  set Q := kernelSubmodule
    (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom) with hQ
  refine le_antisymm ((idealPowerMultiple_le_iff I 1 O Q).2 fun U ↦ ?_)
    (submodule_le_of_affine Q P fun U ↦ ?_)
  · rw [hQ, kernelSubmodule_obj_affine, pow_one]
    exact (Ideal.smul_top_eq_self (I.ideal U)).le
  · rw [hQ, kernelSubmodule_obj_affine, ← Ideal.smul_top_eq_self (I.ideal U), ← pow_one (I.ideal U)]
    exact (idealPowerMultiple_le_iff I 1 O P).mp le_rfl U

/-- On an affine open `U`, the sections of `I · 𝒪_X` are `I(U)`. -/
lemma idealModule_obj_affine {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (idealPowerMultiple I 1 (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U.1) =
      I.ideal U := by
  rw [idealPowerMultiple_unit_eq_kernel I]
  exact kernelSubmodule_obj_affine I U

end DCAG.Algebraization

end
