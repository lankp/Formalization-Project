/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/ArtinianOverLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Equidimensional
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The right adjoint of a linear functor
-/

public section

namespace CategoryTheory.Adjunction

/-- The right adjoint of a linear functor is linear. -/
theorem right_adjoint_linear
    {R : Type*} [CommRing R] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    {F : C ⥤ D} {G : D ⥤ C} [Functor.Linear R F] (adj : F ⊣ G) :
    Functor.Linear R G := by
  constructor
  intro X Y f r
  apply (adj.homEquiv (G.obj X) Y).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  calc
    F.map (G.map (r • f)) ≫ adj.counit.app Y = adj.counit.app X ≫ (r • f) := by
      simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map] using
        adj.counit.naturality (r • f)
    _ = r • (adj.counit.app X ≫ f) := by rw [Linear.comp_smul]
    _ = r • (F.map (G.map f) ≫ adj.counit.app Y) :=
      congrArg (r • ·) (by simpa only [Functor.comp_map, Functor.id_map, Functor.id_obj] using
        (adj.counit.naturality f).symm)
  simp only [Functor.map_smul, Linear.smul_comp]

end CategoryTheory.Adjunction
