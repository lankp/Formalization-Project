/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/IsoDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopRow
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.Exactness
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.Categories.Monoidal.Rigid
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.ConstructionsOfSchemes.PsiCompat.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.ProjMapComposition.Basic

/-!
# The unit of pullback and pushforward along an isomorphism of schemes

For an isomorphism `f` of schemes, the unit `M ⟶ f_* f^* M` of the adjunction of pullback and
pushforward of modules is an isomorphism:
`DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isIso_pullbackPushforwardAdjunction_unit`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open DCAG.AlgebraicGeometry.HigherDirectImage (pushforwardDeltaFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

section Iso

variable {X X' S : Scheme.{u}} (f : X' ⟶ X) [IsIso f] (p : X ⟶ S) (p' : X' ⟶ S)
  (hbase : f ≫ p = p')

/-- For an isomorphism `f`, the unit of `f^* ⊣ f_*` is an isomorphism. -/
public instance isIso_pullbackPushforwardAdjunction_unit :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).unit :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit_isIso_of_L_fully_faithful

end Iso

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
