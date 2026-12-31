/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.LocalCompleteIntersection.FlatAscent
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionComplexity

/-!
# Example: the Betti numbers of the residue field of a regular local ring

A regular local ring is a complete intersection ring
(`LocalCompleteIntersection.isCompleteIntersectionRing_of_isRegularLocalRing`), so the hypothesis
of `LocalCompleteIntersection.hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing` is
satisfiable: the Betti numbers of the residue field of a regular local ring have polynomial
growth.  Here they are $\binom dn$, by
`IsLocalRing.bettiNumber_residueField_of_isRegularLocalRing`.  Likewise the codimension in
`LocalCompleteIntersection.complexity_residueField` exists: it is `0`, and the residue field has
complexity `0`.

## Tags

complete intersection, regular local ring, Betti number
-/

public section

universe u

open IsLocalRing LocalCompleteIntersection

/-- The Betti numbers of the residue field of a regular local ring have polynomial growth, as
those of any complete intersection ring. -/
example (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    HasPolynomialGrowth (bettiNumber A (ResidueField A)) :=
  hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing A
    (isCompleteIntersectionRing_of_isRegularLocalRing A)

/-- The residue field of a regular local ring has complexity `0`: a regular local ring is a
complete intersection ring of codimension `0`. -/
example (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    complexity A (ResidueField A) = 0 := by
  simpa using complexity_residueField A (isCompleteIntersectionRing_of_isRegularLocalRing A) 0
    (by simpa using (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm)
