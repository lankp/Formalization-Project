/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ProperBaseChangeAtAPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.SeparatedMap
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CompactSubset.FlasqueSoft
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSectionsOfCoeff
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.FlatBaseChange
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# A criterion for a base-change morphism of derived functors to be invertible

Let `τ : F ⋙ G ⟶ G' ⋙ F'` be a natural transformation of additive functors between abelian
categories with enough injectives. If `τ` is invertible on injective objects and `F'` is acyclic on
their images under `G'`, then the morphism of right derived functors given by `τ` is invertible.
This is the formal part of the proper base change theorem [Stacks, Tag 09V5].

## Main results

* `DCAG.Cohomology.ProperBaseChange.isIso_baseChangeDerived`: the statement above.

## References

* [Stacks Project, Tag 09V5](https://stacks.math.columbia.edu/tag/09V5)
* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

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

/-- The map from a functor to its right derived functor is invertible on a bounded below complex
whose terms are acyclic. -/
theorem isIso_rightDerivedFunctorPlusUnith_app_of_rightAcyclic
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (K : HomotopyCategory.Plus C)
    (hK : ∀ n, F.rightAcyclic (K.obj.as.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnith.app K) := by
  let η := (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
  have : IsIso (η.app K) := Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic F K.obj.as
    ((HomotopyCategory.plus_quotient_obj_iff _).1 K.property) hK
  rw [← Functor.rightDerived_fac_app _ η (HomotopyCategory.Plus.quasiIso C)
    F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith]
  have : IsIso (Functor.rightDerivedDesc _ η (HomotopyCategory.Plus.quasiIso C)
      F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
  infer_instance

/-- Let `τ : F ⋙ G ⟶ G' ⋙ F'` be invertible on every injective object, and let `F'` be acyclic on
the images of injective objects under `G'`. Then the morphism of right derived functors given by `τ`
is invertible. -/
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
    have := isIso_rightDerivedFunctorPlusUnith_app_of_rightAcyclic F'
      (G'.mapHomotopyCategoryPlus.obj K) (fun n ↦ hacyclic (K.obj.as.X n) (hinj n))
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
