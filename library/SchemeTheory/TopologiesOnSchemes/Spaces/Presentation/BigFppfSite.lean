/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Presentation/BigFppfSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Covering sieves of a big fppf site

Every covering sieve of a big fppf site contains the sieve of one of its chosen covering families.

## Main results

* `AlgebraicGeometry.Space.exists_covering_refining_sieve`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Every covering sieve of a big fppf site is refined by one of its chosen covering
families. -/
theorem exists_covering_refining_sieve (B : BigFppfSite.{u}) {X : B.Schemes} {R : Sieve X}
    (hR : R ∈ B.topology X) :
    ∃ E : PreZeroHypercover X, B.IsCovering ⟨X, E⟩ ∧ E.presieve₀ ≤ R :=
  CategoryTheory.exists_covering_refining_sieve B.IsCovering B.precoverage
    (fun hR ↦ hR.imp fun _ ↦ And.symm) B.isSite hR

end AlgebraicGeometry.Space
