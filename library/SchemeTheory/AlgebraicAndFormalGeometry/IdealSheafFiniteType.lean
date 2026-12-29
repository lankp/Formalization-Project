/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/IdealSheafFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness

/-!
# The module of a quasi-coherent ideal sheaf, and finite generation on affine opens

Let `X` be a scheme and `I` a quasi-coherent ideal sheaf on `X`, presented by its affine-local
ideal data. Forgetting that `I` is an ideal gives a subsheaf `I · 𝒪_X` of the structure sheaf,
which this file identifies with the kernel of `𝒪_X ⟶ (V(I))_* 𝒪_{V(I)}`. The identification
makes `I · 𝒪_X` quasi-coherent, and hence makes the finite-type condition on it affine-local:
when `I · 𝒪_X` is of finite type, the ideal `I(U)` is finitely generated for every affine open
`U`, which is the hypothesis the algebraization theorems of Stacks chapter 52 are stated with.

## Main results

* `DCAG.Algebraization.idealPowerMultiple_unit_eq_kernel` — `I · 𝒪_X` is the kernel of the
  unit map to the pushforward of the structure sheaf of the closed subscheme cut out by `I`.

## Implementation notes

`I · 𝒪_X` is taken to be `idealPowerMultiple I 1 𝒪_X`, the first step of the ideal-power
filtration of the structure sheaf, rather than the kernel, so that it is the same object the
ideal-power filtration is built from. The two agree, and `idealPowerMultiple_unit_eq_kernel` is
that agreement; it is proved affine-locally, where the sections of the kernel are `I(U)` by
`kernelSubmodule_obj_affine` and the sections of `I · 𝒪_X` are `I(U) • Γ(X, U) = I(U)`.

## References

* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- On an affine open `U`, the submodule `I(U) • Γ(X, U)` of `Γ(X, U)` is the ideal `I(U)`. -/
private lemma ideal_smul_top_eq {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    I.ideal U • (⊤ : Submodule Γ(X, U) Γ(X, U)) = (I.ideal U : Submodule Γ(X, U) Γ(X, U)) := by
  rw [Ideal.smul_top_eq_map]
  simp only [Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_self]

/-- The subsheaf `I · 𝒪_X` is the kernel of the unit map `𝒪_X ⟶ (V(I))_* 𝒪_{V(I)}`. -/
public lemma idealPowerMultiple_unit_eq_kernel {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealPowerMultiple I 1 (SheafOfModules.unit X.ringCatSheaf) =
      kernelSubmodule
        (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom) := by
  set O := SheafOfModules.unit X.ringCatSheaf
  set P := idealPowerMultiple I 1 O
  set Q := kernelSubmodule
    (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom) with hQ
  refine le_antisymm ((idealPowerMultiple_le_iff I 1 O Q).2 fun U => ?_)
    (submodule_le_of_affine Q P fun U => ?_)
  · rw [hQ, kernelSubmodule_obj_affine, pow_one]
    exact (ideal_smul_top_eq I U).le
  · rw [hQ, kernelSubmodule_obj_affine, ← ideal_smul_top_eq I U, ← pow_one (I.ideal U)]
    exact (idealPowerMultiple_le_iff I 1 O P).mp le_rfl U

/-- On an affine open `U`, the sections of `I · 𝒪_X` are the ideal `I(U)`. -/
public lemma idealModule_obj_affine {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (idealPowerMultiple I 1 (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U.1) =
      I.ideal U := by
  rw [idealPowerMultiple_unit_eq_kernel I]
  exact kernelSubmodule_obj_affine I U

end DCAG.Algebraization

end

end
