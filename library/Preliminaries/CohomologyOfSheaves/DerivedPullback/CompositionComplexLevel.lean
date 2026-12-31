/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionComplexLevel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComplexes

/-!
# The composition isomorphisms of pullbacks for schemes and for ringed spaces

## Main results

* `DCAG.Scheme.Modules.pullbackComp_eq_modulePullbackComp`: for morphisms of schemes, the
  isomorphism `q^* ⋙ p^* ≅ (p ≫ q)^*` is the one for the underlying ringed spaces.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPullbackComparison)
open DCAG.Cohomology.DerivedPushforwardComposition
  (derivedPullbackCompIsoCanonical_hom_app_comp_comparison)

attribute [local instance] HasDerivedCategory.standard

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u

namespace DCAG.Scheme.Modules

variable {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

/-- The isomorphism `q^* ⋙ p^* ≅ (p ≫ q)^*` for a pair of morphisms of schemes is the one for the
underlying morphisms of ringed spaces. -/
theorem pullbackComp_eq_modulePullbackComp :
    AlgebraicGeometry.Scheme.Modules.pullbackComp p q =
      DCAG.DerivedPullback.Composition.modulePullbackComp p.toLRSHom.toShHom
        q.toLRSHom.toShHom :=
  congrArg
    (Adjunction.leftAdjointCompIso
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction q)
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p)
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)))
    (Iso.ext (NatTrans.ext (funext fun _ ↦ rfl)) :
      AlgebraicGeometry.Scheme.Modules.pushforwardComp p q =
        RingedSpaceModuleAdjunction.modulePushforwardComp
          p.toLRSHom.toShHom q.toLRSHom.toShHom)

end DCAG.Scheme.Modules

end
