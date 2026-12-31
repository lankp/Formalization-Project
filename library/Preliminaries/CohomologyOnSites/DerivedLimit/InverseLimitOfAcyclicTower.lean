/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/InverseLimitOfAcyclicTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Logic.Equiv.Fin.Basic
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Sections over an object of a ringed site

## Main definitions

* `DCAG.Cohomology.SiteInverseLimits.sectionsFunctor`: the sections over an object, as a functor
  from modules to abelian groups.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v w z

namespace DCAG.Cohomology.SiteInverseLimits

/-- The sections over an object of a ringed site, as a functor from modules to abelian groups. -/
abbrev sectionsFunctor (X : RingedSite.{u, v, w}) (U : X.C) :
    SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤ AddCommGrpCat.{z} :=
  SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U) ⋙
    forget₂ (ModuleCat.{z, w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)))
      AddCommGrpCat.{z}

end DCAG.Cohomology.SiteInverseLimits
