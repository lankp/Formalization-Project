/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Witnesses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular local rings are Cohen–Macaulay

## Main results

* `IsRegularLocalRing.isCohenMacaulayLocalRing`: a regular local ring is Cohen–Macaulay.
-/

@[expose] public section

open IsLocalRing

/-- A regular local ring is Cohen–Macaulay. -/
@[ega "0 17.1.3"]
theorem IsRegularLocalRing.isCohenMacaulayLocalRing (R : Type*) [CommRing R]
    [IsRegularLocalRing R] : IsCohenMacaulayLocalRing R :=
  (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay R).mpr
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2
