/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineAlgebraAntiEquivalenceObstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Preliminaries.SetTheory.FlatSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineDirectImageAlgebraQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRan
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDirectImageChartEqualizer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction

/-!
# The number of regular functions on a scheme of a big fppf site

## Main results

* `AlgebraicGeometry.Space.mk_sections_lt_cutoff`: the regular functions on an open of a scheme in a
  big fppf site are fewer than the cutoff. -/

public section

open Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u})

/-- The regular functions on an open of a scheme in a big fppf site are fewer than the cutoff. -/
theorem mk_sections_lt_cutoff {T : Scheme.{u}} (hT : B.Contains T) (U : T.Opens) :
    #Γ(T, U) < B.cutoff :=
  (Scheme.mk_sections_le_two_pow_size T U).trans_lt (B.cutoff_isStrongPrelimit hT)

end AlgebraicGeometry.Space

end
