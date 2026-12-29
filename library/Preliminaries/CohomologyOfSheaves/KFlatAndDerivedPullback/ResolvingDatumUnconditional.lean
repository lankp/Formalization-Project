/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/ResolvingDatumUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackFromTheStalkCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.ResolvingDatum
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# Degreewise pullback of quasi-isomorphisms between K-flat complexes

For a morphism of ringed spaces `f : X ⟶ Y`, degreewise pullback along `f` carries a
quasi-isomorphism between K-flat complexes of `𝒪_Y`-modules to a quasi-isomorphism. Together with
`DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback` (Stacks 06YC), this
inhabits `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.PullbackPreservesKFlat`.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.quasiIso_modulePullback_of_kFlat`:
  degreewise pullback carries a quasi-isomorphism between K-flat complexes of `𝒪_Y`-modules to a
  quasi-isomorphism.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.pullbackPreservesKFlat`: the two facts of
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.PullbackPreservesKFlat` hold.

## References

* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

/-- **Degreewise pullback carries a quasi-isomorphism between K-flat complexes to a
quasi-isomorphism.** -/
theorem quasiIso_modulePullback_of_kFlat {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    {K L : CochainComplex (Modules Y) ℤ} (s : K ⟶ L) (hs : QuasiIso s)
    (hK : KFlat Y K) (hL : KFlat Y L) :
    QuasiIso (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map s) := by
  have hC : KFlat Y (CochainComplex.mappingCone s) := kFlat_mappingCone Y s hK hL
  have hCac : (CochainComplex.mappingCone s).Acyclic :=
    CategoryTheory.Functor.acyclic_mappingCone s hs
  have hpull : (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone s)).Acyclic :=
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.acyclic_pullback_of_kFlat_of_acyclic f
      (CochainComplex.mappingCone s) hC hCac
  exact CategoryTheory.Functor.quasiIso_of_acyclic_mappingCone _ fun i =>
    HomologicalComplex.ExactAt.of_iso (hpull i)
      (CochainComplex.mappingCone.mapHomologicalComplexIso s (DCAG.KFlat.modulePullback f))

/-- The two facts of `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.PullbackPreservesKFlat`
hold:
the degreewise pullback of a K-flat complex is K-flat, and degreewise pullback carries a
quasi-isomorphism between K-flat complexes to a quasi-isomorphism. -/
theorem pullbackPreservesKFlat : PullbackPreservesKFlat.{u} where
  kFlat_pullback := DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback
  quasiIso_pullback := quasiIso_modulePullback_of_kFlat

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
