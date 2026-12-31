/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueAlternatingVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueCechVanishing

/-!
# Alternating Čech acyclicity of flasque sheaves

A flasque sheaf of abelian groups on a topological space has vanishing Čech cohomology in
every positive degree, for every family of open subsets; this is Tag 09SZ, proved for
Mathlib's Čech complex. The same vanishing holds for the *alternating* Čech complex of Tag
01FH, because the canonical inclusion of the alternating Čech complex into the usual one is a
homotopy equivalence (Tag 01FM).

## Main results

* `DCAG.Cech.isZero_alternatingCechComplex_homology_of_isFlasque`: the positive-degree
  homology of the alternating Čech complex of a flasque sheaf of abelian groups vanishes.

## References

* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace Opposite

universe u v

namespace DCAG.Cech

/-- **Alternating Čech acyclicity of a flasque sheaf.** The alternating Čech complex of a
flasque sheaf of abelian groups has vanishing homology in every positive degree, for every
family of open subsets. -/
theorem isZero_alternatingCechComplex_homology_of_isFlasque
    {X : TopCat.{u}} {I : Type v} (U : I → Opens X) (F : TopCat.Sheaf Ab.{v} X)
    [F.IsFlasque] (p : ℕ) (hp : 0 < p) :
    IsZero ((alternatingCechComplex U F.obj).homology p) := by
  classical
  have hmathlib : IsZero (((CategoryTheory.cechComplexFunctor U).obj F.obj).homology p) :=
    DCAG.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque F
      (⨆ i, U i) U rfl p hp
  have hfull : IsZero ((cechComplex U F.obj).homology p) :=
    IsZero.of_iso hmathlib
      ((HomologicalComplex.homologyFunctor Ab.{v} (up ℕ) p).mapIso (cechComplexIso U F.obj))
  obtain ⟨e, -⟩ := @alternatingCechInclusion_homotopyEquivalence X I
    (linearOrderOfSTO WellOrderingRel) U F.obj
  exact IsZero.of_iso hfull (e.toHomologyIso p)

end DCAG.Cech

end
