/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionComplexLevel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel

/-!
# The composition law for the complex-level derived pullback comparison

For composable morphisms of ringed spaces the comparison from derived pullback to degreewise
pullback is compatible with the composition isomorphism of [Stacks Project, Tag 0D5S]. That
statement, `derivedPullbackCompIsoCanonical_hom_app_comp_comparison` in the namespace
`DCAG.Cohomology.DerivedPushforwardComposition`, is about the presentation
`CategoryTheory.DerivedCategory.Qh` of the derived category by the homotopy category. Derived
extension of scalars is instead left derived along `CategoryTheory.DerivedCategory.Q`, so the
affine comparison square of
`Scheme/DerivedCategoriesOfSchemes/RelativeDescentStandardModel.lean` uses the repackaged
comparison `AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison` out of `Q`. This
file transports the composition law to that presentation, and records the two sides of the
resulting cocycle for the morphisms of affine schemes induced by a pair of ring maps
`f : R ⟶ S` and `g : S ⟶ T`.

The content is the `Qh`-level law; the passage to `Q` is that law conjugated by
`CategoryTheory.DerivedCategory.quotientCompQhIso` together with the naturality of the three
comparisons.

## Main results

* `DCAG.Scheme.Modules.pullbackComp_eq_modulePullbackComp` — the pullback-composition
  isomorphism of `AlgebraicGeometry.Scheme.Modules` is the ringed-space one, both being the mate
  of the pushforward-composition isomorphism.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPullbackComparison)
open DCAG.Cohomology.DerivedPushforwardComposition
  (derivedPullbackCompIsoCanonical_hom_app_comp_comparison)

attribute [local instance] HasDerivedCategory.standard

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u

/-! ### The two spellings of the pullback-composition isomorphism -/

namespace DCAG.Scheme.Modules

variable {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

/-- **The pullback-composition isomorphism of a pair of morphisms of schemes is the
ringed-space one.** Both `AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`DCAG.DerivedPullback.Composition.modulePullbackComp` are
`CategoryTheory.Adjunction.leftAdjointCompIso` of the pushforward-composition isomorphism, and
the two pushforward-composition isomorphisms have identity components. -/
theorem pullbackComp_eq_modulePullbackComp :
    AlgebraicGeometry.Scheme.Modules.pullbackComp p q =
      DCAG.DerivedPullback.Composition.modulePullbackComp p.toLRSHom.toShHom
        q.toLRSHom.toShHom :=
  congrArg
    (Adjunction.leftAdjointCompIso
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction q)
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p)
      (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)))
    (Iso.ext (NatTrans.ext (funext fun _ => rfl)) :
      AlgebraicGeometry.Scheme.Modules.pushforwardComp p q =
        RingedSpaceModuleAdjunction.modulePushforwardComp
          p.toLRSHom.toShHom q.toLRSHom.toShHom)

end DCAG.Scheme.Modules

end
