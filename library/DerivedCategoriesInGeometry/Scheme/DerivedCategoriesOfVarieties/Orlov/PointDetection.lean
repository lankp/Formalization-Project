/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PointDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleStalk
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The residue field of a local ring as a module

`residueFieldObj A` is the residue field of the local ring `A`, as an object of the category of
`A`-modules.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Local algebra -/

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

variable (A)

/-- The residue field `κ = A_𝔪 / 𝔪A_𝔪` of a local ring, as an object of `Mod_A`. -/
abbrev residueFieldObj : ModuleCat.{u} A := residueFieldModuleCat (IsLocalRing.maximalIdeal A)

end Local

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

end
