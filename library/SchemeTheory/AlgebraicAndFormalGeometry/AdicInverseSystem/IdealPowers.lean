/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/IdealPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.ModulesOnSites.IdealSubsheaf

/-!
# Morphisms and multiples by powers of an ideal sheaf

## References

* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf
  sectionsModuleRingCatSheaf

/-- A morphism `M ⟶ N` maps `I ^ n M` into every submodule of `N` that contains `I ^ n N`. -/
lemma idealPowerMultiple_le_sheafSubmoduleComap {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) {M N : X.Modules} (f : M ⟶ N) (Q : N.Submodule)
    (hq : idealPowerMultiple I n N ≤ Q) :
    idealPowerMultiple I n M ≤ AlgebraicGeometry.sheafSubmoduleComap f Q := by
  refine (idealPowerMultiple_le_iff I n M _).2 fun U ↦ ?_
  have hqU : I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(N, U)) ≤ Q.toSubmodule.obj (op U.1) :=
    (idealPowerMultiple_le_iff I n N Q).mp hq U
  exact (Submodule.smul_top_le_comap_smul_top (I.ideal U ^ n)
    (ModuleCat.Hom.hom (f.val.app (op U.1)))).trans (Submodule.comap_mono hqU)

/-- A morphism that factors through the zero submodule is zero. -/
lemma comp_sheafBot_ι_eq_zero {X : Scheme.{u}} {M T : X.Modules}
    (g : T ⟶ (⊥ : M.Submodule).toSheafOfModules) :
    g ≫ (⊥ : M.Submodule).ι = (0 : T ⟶ M) := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  have hx : ((g.app V).hom x).1 ∈ (⊥ : Submodule (X.ringCatSheaf.obj.obj (op V)) Γ(M, V)) :=
    (SetLike.ext_iff.mp (SheafOfModules.Submodule.bot_obj M (op V)) _).mp
      ((g.app V).hom x).property
  simp only [Scheme.Modules.Hom.zero_app]
  exact (Submodule.mem_bot _).mp hx

end DCAG.Algebraization

end
