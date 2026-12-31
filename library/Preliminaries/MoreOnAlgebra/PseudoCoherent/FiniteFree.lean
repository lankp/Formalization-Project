/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/FiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent

/-!
# Finite free modules are pseudo-coherent

A finite free module over a ring `R` is a pseudo-coherent object of `D(R)`: the complex
concentrated in degree `0` with that value is a bounded complex of finite free modules
representing it.

## Main results

* `DCAG.PseudoCoherence.isModulePseudoCoherent_of_finite_free`: a finite free module is
  pseudo-coherent, Stacks 064Q (4).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.PseudoCoherence

universe v u

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

/-- A finite free module is pseudo-coherent. The complex concentrated in degree `0` with
value `M` is a bounded complex of finite free `R`-modules representing `M` in `D(R)`. -/
theorem isModulePseudoCoherent_of_finite_free (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : IsModulePseudoCoherent (R := R) M := by
  classical
  let E := (CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M)
  refine ⟨E, ⟨⟨0, inferInstance⟩, ?_⟩,
    ⟨((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) 0).app (ModuleCat.of R M)).symm⟩⟩
  intro i
  by_cases hi : i = 0
  · subst i
    let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of R M)).toLinearEquiv
    exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
      Module.Free.of_equiv e.symm⟩
  · have hz : IsZero (E.X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R M) i hi
    have : Subsingleton (E.X i) := ModuleCat.isZero_iff_subsingleton.mp hz
    exact ⟨inferInstance, inferInstance⟩

end DCAG.PseudoCoherence
