/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/LocallySplitShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.RestrictFree

/-!
# Restriction to an open subscheme is exact

## Main results

* `AlgebraicGeometry.Scheme.Modules.shortExact_map_restrictFunctor`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Restriction of modules along an open immersion preserves short exact sequences. -/
theorem shortExact_map_restrictFunctor {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (restrictFunctor j)).ShortExact := by
  have hcol : PreservesColimitsOfSize.{u, u} (restrictFunctor j) :=
    (Adjunction.ofIsLeftAdjoint (restrictFunctor j)).leftAdjoint_preservesColimits
  have hlim := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (restrictFunctor j)).1 inferInstance S hS
  have hepi := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (restrictFunctor j)).1 inferInstance S hS
  exact { exact := hlim.1, mono_f := hlim.2, epi_g := hepi.2 }

end AlgebraicGeometry.Scheme.Modules
