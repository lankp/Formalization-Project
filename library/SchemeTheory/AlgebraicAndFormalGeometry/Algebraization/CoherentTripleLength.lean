/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTriple
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
import SchemeTheory.Descent.FlatBaseChange.Descent
import SchemeTheory.Descent.ModuleFiniteness.FiniteType
import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue

/-!
# Global sections of coherent modules on affine schemes

## Main results

* `DCAG.Algebraization.finite_globalSections_of_isCoherent`: they form a finite module.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsModuleΓPresheaf

/-- A submodule that is zero as a sheaf has no sections but zero. -/
theorem submodule_obj_eq_bot_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (N : F.Submodule) (hN : IsZero N.toSheafOfModules) (V : X.Opens) :
    N.toSubmodule.obj (op V) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  exact congrArg Subtype.val
    ((DCAG.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero hN V).elim
      (⟨x, hx⟩ : Γ(N.toSheafOfModules, V)) 0)

/-- The global sections of a coherent module on an affine scheme form a finite module. -/
theorem finite_globalSections_of_isCoherent {R : CommRingCat.{u}}
    (M : (Spec R).Modules) (hM : _root_.SheafOfModules.IsCoherent M) :
    Module.Finite R (moduleSpecΓFunctor.obj M) := by
  have : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent M
  have : M.IsFiniteType := _root_.SheafOfModules.IsCoherent.isFiniteType
  have hfinite : (tilde (moduleSpecΓFunctor.obj M)).IsFiniteType :=
    _root_.AlgebraicGeometry.isFiniteType_of_iso (asIso M.fromTildeΓ).symm inferInstance
  exact (AlgebraicGeometry.tilde_isFiniteType_iff _).mp hfinite

end DCAG.Algebraization
