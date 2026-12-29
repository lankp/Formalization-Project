/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ProperBaseChangeAtAPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Mathlib.Topology.SeparatedMap
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSections
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Preliminaries.CohomologyOfSheaves.SpectralSpaceLimit.CohomologyOnACofilteredLimit
public import Preliminaries.CohomologyOfSheaves.CompactSubset.FlasqueSoft
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSectionsOfCoeff
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.FlatBaseChange
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.ComparisonAndDegreeZero
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Proper base change in topology

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces which is closed and separated, and
let `y` be a point of `Y` whose fibre `f⁻¹(y)` is quasi-compact. This file proves
[Stacks, Tag 09V5]: for every bounded below complex `E` of `𝒪_X`-modules the canonical
base-change morphism

`(Rf_* E)_y ⟶ RΓ(f⁻¹(y), E|_{f⁻¹(y)})`

of [Stacks, Tag 02N7] is an isomorphism in the bounded below derived category of
`𝒪_{Y,y}`-modules, naturally in `E`.

## References

* [Stacks Project, Tag 09V5](https://stacks.math.columbia.edu/tag/09V5)
* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open AlgebraicGeometry RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.ProperBaseChange

universe u

noncomputable section

/-! ### Invertibility of a descended base-change morphism -/

section Criterion

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- A transformation which is invertible on every term of a bounded below complex is invertible
after applying it degreewise on the bounded below homotopy category. -/
theorem isIso_mapPlus_app_of_components
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (E H : A ⥤ B) [E.Additive] [H.Additive] (τ : E ⟶ H)
    {K : HomotopyCategory.Plus A}
    (hτ : ∀ n : ℤ, IsIso (τ.app (K.obj.as.X n))) :
    IsIso ((DCAG.Cohomology.BaseChange.mapPlus τ).app K) := by
  have : ∀ n : ℤ, IsIso (((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      K.obj.as).f n) := hτ
  have hcomplex : IsIso ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj.as) :=
    HomologicalComplex.Hom.isIso_of_components _
  have hhom : IsIso ((τ.mapHomotopyCategory (ComplexShape.up ℤ)).app K.obj) := by
    change IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj.as))
    infer_instance
  have : IsIso ((HomotopyCategory.Plus.ι B).map
    ((DCAG.Cohomology.BaseChange.mapPlus τ).app K)) := hhom
  exact isIso_of_reflects_iso _ (HomotopyCategory.Plus.ι B)

/-- **A descended base-change morphism is invertible when the underived comparison is invertible
at every injective object and the lower-right functor is acyclic on the images of injectives.** -/
theorem isIso_baseChangeDerived
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
    [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
    (τ : F ⋙ G ⟶ G' ⋙ F') (hτ : ∀ M : A, Injective M → IsIso (τ.app M))
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    [IsIso G'.rightDerivedFunctorPlusUnith]
    (hacyclic : ∀ M : A, Injective M → F'.rightAcyclic (G'.obj M)) :
    IsIso (DCAG.Cohomology.BaseChange.derived F F' G G' τ e) := by
  have hK (K : HomotopyCategory.Plus A) (hinj : ∀ n, Injective (K.obj.as.X n)) :
      IsIso ((DCAG.Cohomology.BaseChange.onHomotopy F F' G G' τ e).app K) := by
    have : IsIso ((DCAG.Cohomology.BaseChange.mapPlus τ).app K) :=
      isIso_mapPlus_app_of_components _ _ τ (fun n => hτ _ (hinj n))
    have htot : IsIso (((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
          (G'.mapHomotopyCategoryPlus.obj K)) :=
      Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic F'
        (G'.mapHomotopyCategoryPlus.obj K).obj.as
        ((HomotopyCategory.plus_quotient_obj_iff _).1
          (G'.mapHomotopyCategoryPlus.obj K).property)
        (fun n => hacyclic (K.obj.as.X n) (hinj n))
    have : IsIso (F'.rightDerivedFunctorPlusUnith.app
        (G'.mapHomotopyCategoryPlus.obj K)) := by
      rw [← Functor.rightDerived_fac_app _
        ((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
          DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
        (HomotopyCategory.Plus.quasiIso C) F'.rightDerivedFunctorPlus
        F'.rightDerivedFunctorPlusUnith]
      have : IsIso (Functor.rightDerivedDesc _
          ((F'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
            DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
          (HomotopyCategory.Plus.quasiIso C) F'.rightDerivedFunctorPlus
            F'.rightDerivedFunctorPlusUnith) :=
        (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
      infer_instance
    dsimp only [DCAG.Cohomology.BaseChange.onHomotopy, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  unfold DCAG.Cohomology.BaseChange.derived
  rw [← Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc,
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_iff_isIso]
  exact fun K => hK _ (fun _ => inferInstance)

end Criterion

end

end DCAG.Cohomology.ProperBaseChange

end
