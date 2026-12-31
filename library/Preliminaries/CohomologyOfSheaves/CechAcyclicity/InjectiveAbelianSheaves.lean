/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechAcyclicityOfInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueCechVanishing
import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing

/-!
# Čech acyclicity of injective abelian sheaves

## Main results

* `DCAG.Cohomology.AbelianVanishing.isZero_cechComplex_homology_of_injective`: the Čech cohomology
  of an injective abelian sheaf vanishes in positive degrees. -/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Cohomology.AbelianVanishing

variable {X : Type u} [TopologicalSpace X]

/-- The Čech cohomology of an injective abelian sheaf vanishes in positive degrees, for every family
of opens: the sheaf is flasque. -/
theorem isZero_cechComplex_homology_of_injective {ι : Type u}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F]
    (U : ι → Opens X) (p : ℕ) (hp : 0 < p) :
    IsZero (((cechComplexFunctor U).obj F.obj).homology p) :=
  have : Injective (C := TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) F := ‹Injective F›
  have := CechOne.isFlasque_of_injective (X := TopCat.of X) F
  FlasqueCech.isZero_cechComplex_homology_of_isFlasque (X := TopCat.of X) F (⨆ i, U i) U rfl p hp

end DCAG.Cohomology.AbelianVanishing

end
