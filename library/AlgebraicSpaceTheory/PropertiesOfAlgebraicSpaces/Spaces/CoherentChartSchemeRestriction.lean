/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentChartSchemeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence

/-!
# Finiteness of sections and the comparison of small étale sites

This file gives the étale chart of $X$ that corresponds to an open of the scheme of a chart, and
shows that finiteness of the sections of a sheaf of modules passes to direct images and along
isomorphisms.

## Main definitions

* `AlgebraicGeometry.Space.chartFppfObject`: the object of the big fppf site over $S$ of an étale
  chart.
* `AlgebraicGeometry.Space.openChartOfComparison`: the étale chart of $X$ given by an open of the
  scheme of an étale chart.

## Main results

* `AlgebraicGeometry.Space.openChartOfComparisonTopIso`: the open `⊤` gives the chart itself.
* `DCAG.Module.finite_of_surjective_of_smul_eq`: finiteness of a module descends along a surjective
  ring map.
* `DCAG.SheafOfModules.moduleFinite_sections_pushforward`,
  `DCAG.SheafOfModules.moduleFinite_sections_of_iso`: finiteness of the sections of a direct image
  and of an isomorphic sheaf of modules.
* `DCAG.SheafOfModules.bijective_reindexBackSharp_app`,
  `AlgebraicGeometry.SmallEtale.bijective_structureMap_hom_app`: the maps of structure sheaves of
  the two comparisons of sites are bijective.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Module

/-- If the ring `R` acts on `N` through a surjective ring map `f : R →+* R'` and `N` is a finite
module over `R'`, then `N` is a finite module over `R`. -/
theorem finite_of_surjective_of_smul_eq {R R' : Type*} [Ring R] [Ring R'] {N : Type*}
    [AddCommGroup N] [Module R N] [Module R' N] (f : R →+* R')
    (hf : Function.Surjective f) (hsmul : ∀ (r : R) (n : N), r • n = f r • n)
    (hfin : Module.Finite R' N) : Module.Finite R N := by
  obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
  have key : ∀ n : N, n ∈ Submodule.span R' (s : Set N) → n ∈ Submodule.span R (s : Set N) := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r' x _ hx =>
        obtain ⟨r, rfl⟩ := hf r'
        exact (hsmul r x) ▸ Submodule.smul_mem _ r hx
  exact Module.finite_def.2 ⟨s, eq_top_iff.2 fun n _ ↦ key n (hs ▸ Submodule.mem_top)⟩

end DCAG.Module

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-- The object of the big fppf site over $S$ of an étale chart of $X$. -/
noncomputable abbrev chartFppfObject (V : SmallEtale B S hS X.1) : BigFppfOver B S hS :=
  (SmallEtale.toOver B S hS X.1).obj V

/-- The étale chart of $X$ that corresponds to an open `W` of the scheme of an étale chart, through
the equivalences between the slice at the chart, the small étale site of the chart and the small
étale site of its scheme. -/
noncomputable abbrev openChartOfComparison (V : SmallEtale B S hS X.1)
    (W : (chartScheme V).Opens) : SmallEtale B S hS X.1 :=
  ((SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor.obj
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X V)).inverse.obj
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme V) (chartFppfObject B S hS X V).left.property W))).left

/-- The étale chart that corresponds to the open `⊤` of the scheme of an étale chart is isomorphic
to that chart. -/
noncomputable def openChartOfComparisonTopIso (V : SmallEtale B S hS X.1) :
    openChartOfComparison B S hS X V ⊤ ≅ V :=
  (Over.forget V).mapIso
    ((((_root_.AlgebraicGeometry.SmallEtale.isTerminalOpensObjTop (associatedBigEtaleSite B)
        (chartScheme V) (chartFppfObject B S hS X V).left.property).isTerminalObj
          (representedSmallEtaleEquivalence B S hS
            (chartFppfObject B S hS X V)).inverse _).isTerminalObj
          (SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor _).uniqueUpToIso
      Over.mkIdTerminal)

end AlgebraicGeometry.Space

namespace DCAG.SheafOfModules

universe w m v₁ v₂ u₁ u₂

open CategoryTheory

/-- If the sections of `N` over `F.obj A` form a finite module and `φ` is surjective at `A`, then
the sections over `A` of the direct image of `N` along `F` and `φ` form a finite module. -/
theorem moduleFinite_sections_pushforward {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : CategoryTheory.Sheaf J RingCat.{w}} {R : CategoryTheory.Sheaf K RingCat.{w}}
    [F.IsContinuous J K] (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    (N : _root_.SheafOfModules.{m} R) (A : C)
    (hφ : Function.Surjective (φ.hom.app (Opposite.op A)).hom)
    (h : Module.Finite (R.obj.obj (Opposite.op (F.obj A)))
      (N.val.obj (Opposite.op (F.obj A)))) :
    Module.Finite (S.obj.obj (Opposite.op A))
      (((_root_.SheafOfModules.pushforward.{m} φ).obj N).val.obj (Opposite.op A)) :=
  @DCAG.Module.finite_of_surjective_of_smul_eq _ _ _ _ _ _
    (((_root_.SheafOfModules.pushforward.{m} φ).obj N).val.obj (Opposite.op A)).isModule
    (N.val.obj (Opposite.op (F.obj A))).isModule (φ.hom.app (Opposite.op A)).hom hφ
    (fun _ _ ↦ rfl) h

/-- If `F ≅ G` and the sections of `G` over `A` form a finite module, so do the sections of `F` over
`A`. -/
theorem moduleFinite_sections_of_iso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : CategoryTheory.Sheaf J RingCat.{w}}
    {F G : _root_.SheafOfModules.{m} R} (e : F ≅ G) (A : C)
    (h : Module.Finite (R.obj.obj (Opposite.op A)) (G.val.obj (Opposite.op A))) :
    Module.Finite (R.obj.obj (Opposite.op A)) (F.val.obj (Opposite.op A)) :=
  have e' : F.val.obj (Opposite.op A) ≅ G.val.obj (Opposite.op A) :=
    { hom := e.hom.val.app (Opposite.op A)
      inv := e.inv.val.app (Opposite.op A)
      hom_inv_id := congrArg (fun k : F ⟶ F ↦ k.val.app (Opposite.op A)) e.hom_inv_id
      inv_hom_id := congrArg (fun k : G ⟶ G ↦ k.val.app (Opposite.op A)) e.inv_hom_id }
  have := h
  Module.Finite.equiv e'.toLinearEquiv.symm

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- The map of sheaves of rings of the inverse of an equivalence of ringed sites is bijective on
sections. -/
theorem bijective_reindexBackSharp_app (e : C' ≌ C)
    [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (R : CategoryTheory.Sheaf J RingCat.{w}) (A : C) :
    Function.Bijective ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)).hom := by
  have : IsIso ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)) := by
    change IsIso (R.obj.map (e.counit.app A).op)
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A))

/-- The map of sheaves of rings of the inverse of an equivalence of ringed sites is surjective on
sections. -/
theorem surjective_reindexBackSharp_app (e : C' ≌ C)
    [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (R : CategoryTheory.Sheaf J RingCat.{w}) (A : C) :
    Function.Surjective ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)).hom :=
  (bijective_reindexBackSharp_app e R A).2

end DCAG.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

/-- The map from the sections of the structure sheaf of `S` over an open to those over the same open
in the small étale site is bijective. -/
theorem bijective_structureMap_hom_app (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : S.Opens) :
    Function.Bijective ((structureMap B S hS).hom.app (Opposite.op U)).hom := by
  have : IsIso ((structureMap B S hS).hom.app (Opposite.op U)) := by
    rw [structureMap_hom_app]
    exact Iso.isIso_hom ((CategoryTheory.forget₂ CommRingCat RingCat.{u}).mapIso
      (Scheme.Opens.topIso U).symm)
  exact ConcreteCategory.bijective_of_isIso ((structureMap B S hS).hom.app (Opposite.op U))

/-- The map from the sections of the structure sheaf of `S` over an open to those over the same open
in the small étale site is surjective. -/
theorem surjective_structureMap_hom_app (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : S.Opens) :
    Function.Surjective ((structureMap B S hS).hom.app (Opposite.op U)).hom :=
  (bijective_structureMap_hom_app B S hS U).2

end AlgebraicGeometry.SmallEtale

end
