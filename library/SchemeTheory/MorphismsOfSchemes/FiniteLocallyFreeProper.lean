/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFreeProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank

/-!
# Finiteness of a finite locally free morphism of a given rank

* `DCAG.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank`: a finite locally free morphism of rank `r`
  is finite.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Morphisms

/-- A finite locally free morphism of rank `r` is finite, flat and locally of finite presentation.
-/
private theorem isFinite_and_flat_and_locallyOfFinitePresentation_of_isFiniteLocallyFreeOfRank
    {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) [IsFiniteLocallyFreeOfRank f r] :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f :=
  (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp
    (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r)

/-- A finite locally free morphism of rank `r` is finite. -/
theorem isFinite_of_isFiniteLocallyFreeOfRank {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ)
    [IsFiniteLocallyFreeOfRank f r] : IsFinite f :=
  (isFinite_and_flat_and_locallyOfFinitePresentation_of_isFiniteLocallyFreeOfRank f r).1

end DCAG.Morphisms

end
