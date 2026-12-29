/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GenericFlatness/FlatSingleDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Derived pullback of a flat module placed in degree zero

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `F` be a flat `𝒪_Y`-module. Then `F`,
viewed as a complex concentrated in degree `0`, is K-flat, so the canonical comparison from the
derived pullback to the degreewise pullback is invertible on it and `Lf^*(F[0])` is the ordinary
pullback `f^*F` placed in degree `0`. Since `f^*F` is again flat, the class of objects of the
derived category isomorphic to a flat module in degree `0` is preserved by `Lf^*`.

For a surjective morphism of schemes of finite presentation and an object of `D_QCoh(𝒪_S)` with
no positive cohomology this is one of the two implications of the equivalence of Stacks 0H89; the
equivalence itself is `AlgebraicGeometry.exists_isFlat_iff_exists_isFlat_derivedPullback` in
`StacksFrontier.AlgebraicGeometry.GenericFlatness.FlatSingleDerivedPullbackConverse`.

## Main results

* `DCAG.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIso` — the isomorphism
  `Lf^*(F[0]) ≅ (f^*F)[0]` for a flat `𝒪_Y`-module `F`.

## Implementation notes

The comparison `Lf^* ⟶ f^*` is invertible on K-flat complexes by Stacks 06YJ, and a flat module
in a single degree is K-flat by Stacks 06YQ. Those two inputs are
`DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat` and
`DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat`; the latter produces K-flatness at
the `CochainComplex.singleFunctor` spelling of the single complex while the former wants the
`HomotopyCategory.quotient` spelling, so the invertibility is restated once at the
`HomotopyCategory.singleFunctor` spelling that the comparison's component needs. That restatement
is the only step of `derivedPullbackSingleIso` that is not a Mathlib identity between the single
functors and the localization functors.

*The model of the derived categories.* The statements here are at `HasDerivedCategory.standard`,
because the Stacks 06YJ comparison is, and `HasDerivedCategory` carries the localized category as
data, so a result at one model does not transport to another. Consequently the categories of
modules are spelled `SheafOfModules (structureSheafRing S.toRingedSpace)`
rather than `S.Modules`, and the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean` is deliberately not
imported: the two
spellings are the same type, so importing it would put two instances at different morphism
universes in range of one goal. For the same reason `D_QCoh(𝒪_S)` appears as the condition that
every cohomology sheaf be quasi-coherent rather than as the full subcategory
`DCAG.Duality.quasiCoherentDerivedCategory`, which is fixed at the locally small model.

Only the implication (1) ⇒ (2) of Stacks 0H89 is proved here; the converse, which is the
substance of that tag, is `exists_isFlat_of_exists_isFlat_derivedPullback` in the namespace
`DCAG.Cohomology.FlatSingleDerivedPullbackConverse`, and the tag is registered on the
equivalence. Neither the surjectivity of `f`, nor its finite presentation, nor the
quasi-coherence and vanishing hypotheses on `M` are used in the direction proved here; they are
carried in `AlgebraicGeometry.exists_isFlat_derivedPullback_of_exists_isFlat` so that it states
the implication at the hypotheses of the tag, while `exists_isFlat_derivedPullback` records the
same conclusion for an arbitrary morphism of ringed spaces.

## References

* [The Stacks Project, Lemma 37.54.3 (0H89)](https://stacks.math.columbia.edu/tag/0H89)
* [The Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [The Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [The Stacks Project, Tag 0H97](https://stacks.math.columbia.edu/tag/0H97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Cohomology.FlatSingleDerivedPullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **The derived pullback of a flat module placed in degree zero.** For `F` a flat
`𝒪_Y`-module, `Lf^*(F[0])` is the degreewise pullback `f^*F` placed in degree `0`: the complex
`F[0]` is K-flat, so the comparison `Lf^* ⟶ f^*` is invertible on it. -/
def derivedPullbackSingleIso (F : SheafOfModules.{u} (structureSheafRing Y))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) F) :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj F) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
        ((modulePullback f).obj F) := by
  haveI : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj F)) :=
    DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f _
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat Y.sheaf F hF 0)
  exact (derivedPullback f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQh
        (SheafOfModules.{u} (structureSheafRing Y)) 0).app F) ≪≫
    asIso ((derivedPullbackComparison f).app _) ≪≫
    DerivedCategory.Qh.mapIso (((modulePullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app _) ≪≫
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback f) (ComplexShape.up ℤ) 0).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{u} (structureSheafRing X)) 0).app
      ((modulePullback f).obj F)).symm

end DCAG.Cohomology.FlatSingleDerivedPullback

end
