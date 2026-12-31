/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/IdealMultipleKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
import Preliminaries.ModulesOnSites.Presheaf.WellPowered
import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
import SchemeTheory.Schemes.Duality.SheafSubquotient

/-!
# The kernel of the restriction to a closed subscheme

## Main results

* `DCAG.Algebraization.kernelSubmodule_unit_app_eq_idealMultiple`: for a closed immersion `v` with
  ideal sheaf `I` and a quasi-coherent module `F`, the kernel of `F ⟶ v_* v^* F` is `I F`.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace DCAG.Algebraization

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
  {V : Scheme.{u}} (v : V ⟶ X) [IsClosedImmersion v] (hv : v.ker = I ^ n)

include hv in
/-- Let `v` be a closed immersion with ideal sheaf `I ^ n` and `F` a quasi-coherent module. Then the
kernel of `F ⟶ v_* v^* F` is `I ^ n F`. -/
theorem kernelSubmodule_unit_app_eq_idealPowerMultiple [F.IsQuasicoherent] :
    kernelSubmodule ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F) =
      idealPowerMultiple I n F := by
  have := isIso_idealQuotientPushforwardMap I n F v hv
  have e : ∀ (U : (TopologicalSpace.Opens X)ᵒᵖ) (t : _),
      ((inv (idealQuotientPushforwardMap I n F v hv)).val.app U).hom
        (((idealQuotientPushforwardMap I n F v hv).val.app U).hom t) = t := by
    intro U t
    have h : ((idealQuotientPushforwardMap I n F v hv ≫
        inv (idealQuotientPushforwardMap I n F v hv)).val.app U).hom t = t := by
      rw [IsIso.hom_inv_id]; rfl
    exact h
  rw [← idealQuotientPushforwardMap_π I n F v hv,
    AlgebraicGeometry.kernelSubmodule_comp_eq _ _
      (fun U a b hab ↦ by rw [← e U a, ← e U b, hab]),
    kernelSubmodule_cokernel_π_ι]

/-- Let `v` be a closed immersion with ideal sheaf `I` and `F` a quasi-coherent module. Then the
kernel of `F ⟶ v_* v^* F` is `I F`. -/
theorem kernelSubmodule_unit_app_eq_idealMultiple {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {V : Scheme.{u}} (v : V ⟶ X) [IsClosedImmersion v] :
    kernelSubmodule ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F) =
      idealPowerMultiple v.ker 1 F :=
  kernelSubmodule_unit_app_eq_idealPowerMultiple v.ker 1 F v (pow_one _).symm

end DCAG.Algebraization
