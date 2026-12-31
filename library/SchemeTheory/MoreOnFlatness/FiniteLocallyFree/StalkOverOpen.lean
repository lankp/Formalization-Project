/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/StalkOverOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite

/-!
# Stalks of a module that is free on an open

## Main results

* `AlgebraicGeometry.free_stalk_finitePresentation_of_generatingSections`: a module that is free of
  finite rank on an open `W` has finite free stalks at the points of `W` and is of finite
  presentation on a neighbourhood.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `M` be a module with a finite family of sections on an open `W` that makes `M` free there.
At every point of `W` the stalk of `M` is finite and free, and `M` is of finite presentation on a
neighbourhood. -/
theorem free_stalk_finitePresentation_of_generatingSections {X : Scheme.{u}} (M : X.Modules)
    (W : X.Opens) (σ : (M.over W).GeneratingSections) (hσ : IsIso σ.π) (hIfin : Finite σ.I)
    (z : X) (hz : z ∈ W) :
    Module.Free (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      Module.Finite (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      ∃ V₂ : X.Opens, z ∈ V₂ ∧
        ((Scheme.Modules.pullback V₂.ι).obj M).IsFinitePresentation := by
  obtain ⟨e⟩ := DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv W M σ hz
  let b : Module.Basis σ.I (X.presheaf.stalk z) (M.presheaf.stalk z) := Module.Basis.ofRepr e
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, W, hz, ?_⟩
  exact (SheafOfModules.isFinitePresentation W.toScheme.ringCatSheaf).prop_of_iso
    ((DCAG.Modules.restrictIsoFree W M σ.I (asIso σ.π)).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M)
    (DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite W.toScheme σ.I)

end AlgebraicGeometry
