/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelNaturalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelReduction
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackSingleNaturality
public import SchemeTheory.Varieties.Smooth.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The coherent modules as an object property

## Main definitions

* `DCAG.Duality.coherentObjects`: the coherent modules on a scheme, as an object property.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Duality

attribute [local instance 100000] HasDerivedCategory.standard

/-- The coherent modules on a scheme, as an object property. -/
def coherentObjects (X : Scheme.{u}) : ObjectProperty X.Modules := fun F => F.IsCoherent

end DCAG.Duality

end
