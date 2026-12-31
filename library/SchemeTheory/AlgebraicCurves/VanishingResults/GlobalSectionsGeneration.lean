/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/GlobalSectionsGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Preliminaries.ModulesOnSites.Sheaf.StalkEpiMono
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing

/-!
# Global sections of modules on a curve: imports

The modules on supports, dévissage and vanishing for coherent modules with zero-dimensional support.
-/
