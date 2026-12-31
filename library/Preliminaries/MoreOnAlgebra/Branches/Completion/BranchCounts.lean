/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Branches/Completion/BranchCounts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The henselization of a henselian local ring

A henselian local ring is its own henselization.

## Main results

* `isHenselization_self`: the statement above.

## References

* [Stacks Project, Tag 0C29](https://stacks.math.columbia.edu/tag/0C29)
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

/-- A henselian local ring is its own henselization. -/
theorem isHenselization_self (R : Type u) [CommRing R]
    [HenselianLocalRing R] : IsHenselization R (ResidueField R) R := by
  have het : (CommAlgCat.etale.{u} R) (CommAlgCat.of R R) := by
    change Algebra.Etale R R
    infer_instance
  exact IsHenselization.of_ind_etale.{u, u, u} inferInstance
    (CategoryTheory.ObjectProperty.le_ind (CommAlgCat.etale.{u} R) (CommAlgCat.of R R) het)
    ⟨RingEquiv.refl _, by intro x; simp⟩
