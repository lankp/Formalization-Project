/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.ChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.ChartShift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.Model
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexLocalShift
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.DerivedCategories.Functors.SingleFunctorExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.Schemes.Modules.PicardTransport

/-!
# Invertible objects of `D(𝒪_X)` are étale locally shifts of invertible modules

An object of the derived category `D(𝒪_X)` of an algebraic space `X` is invertible for the derived
tensor product if and only if every scheme étale over `X` has an étale covering on whose members
it is represented by a shift of an invertible module.  This is [Stacks, Tag 0FPY] for the small
étale site of `X`.

## Main definitions

* `AlgebraicGeometry.Space.IsInvertibleModuleShiftOnChart`: the restriction of an object of
  `D(𝒪_X)` to an étale chart is a shift of an invertible module.
* `AlgebraicGeometry.Space.invertibleModuleShiftSieve`: the charts over a given one with this
  property.

## Main results

* `AlgebraicGeometry.Space.isInvertible_iff_invertibleModuleShiftSieve_mem`: an object of `D(𝒪_X)`
  is invertible if and only if it is étale locally a shift of an invertible module.

## Implementation notes

[Stacks, Tag 0FPY] is available for ringed sites whose objects and sections lie in one universe,
hence for the model of the small étale site of `X`.  The slices of the model, the slices of the
small étale site and the algebraic spaces of the étale charts have equivalent categories of
modules, and these equivalences preserve and reflect invertible modules.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X : AlgebraicSpaces B S hS}

/-- A module on the slice of the small étale site at an étale chart `c` is invertible if and only if
the module on the algebraic space of `c` it corresponds to is ([Stacks, Tag 04M0]). -/
theorem isInvertibleModule_chartModuleSliceEquiv_iff (c : SmallEtale B S hS X.1)
    (L : SheafOfModules.{u} ((structureRingSheaf B S hS X).over c)) :
    IsInvertibleModule (chartSpace B S hS X c) ((chartModuleSliceEquiv B S hS X c).functor.obj L) ↔
      DCAG.SheafOfModules.IsInvertible ((structureSheaf B S hS X.1 X.2).over c).obj
        ((structureRingSheaf B S hS X).over c).property L := by
  refine DCAG.SheafOfModules.Picard.isInvertible_functor_obj_iff
    ((structureSheaf B S hS X.1 X.2).over c).obj ((structureRingSheaf B S hS X).over c).property
    (structureSheaf B S hS (chartSpace B S hS X c).1 (chartSpace B S hS X c).2).obj
    (structureRingPresheaf_isSheaf B S hS _ _)
    (chartModuleSliceEquiv B S hS X c) (Iso.refl _) ?_ L
  · let H : SmallEtale B S hS (chartSpace B S hS X c).1 ⥤ Over c :=
      SmallEtale.chartLocalization B S hS X.1 c
    have : H.IsContinuous (SmallEtale.topology B S hS (chartSpace B S hS X c).1)
        ((SmallEtale.topology B S hS X.1).over c) :=
      isContinuous_chartLocalization_chartSpace B S hS X c
    have : H.IsDenseSubsite (SmallEtale.topology B S hS (chartSpace B S hS X c).1)
        ((SmallEtale.topology B S hS X.1).over c) :=
      SmallEtale.isDenseSubsite_chartLocalization B S hS X.1 c
    exact fun M N ↦ DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso
      ((structureSheaf B S hS X.1 X.2).over c).obj ((structureRingSheaf B S hS X).over c).property
      H M N

/-- A module on the slice of the small étale site at the image of `V` is invertible if and only if
the module on the slice of the model at `V` it corresponds to is. -/
theorem isInvertibleModuleOver_modelSliceModulesEquiv_iff
    (V : (smallEtaleModelRingedSite B S hS X.1 X.2).C)
    (L : SheafOfModules.{u} ((structureRingSheaf B S hS X).over
      ((smallEtaleModelEquivalence B S hS X.1).functor.obj V))) :
    RingedSite.InvertibleDerived.IsInvertibleModuleOver (smallEtaleModelRingedSite B S hS X.1 X.2) V
        ((modelSliceModulesEquiv B S hS X V).functor.obj L) ↔
      DCAG.SheafOfModules.IsInvertible ((structureSheaf B S hS X.1 X.2).over
        ((smallEtaleModelEquivalence B S hS X.1).functor.obj V)).obj
        ((structureRingSheaf B S hS X).over _).property L := by
  refine DCAG.SheafOfModules.Picard.isInvertible_functor_obj_iff
    ((structureSheaf B S hS X.1 X.2).over
      ((smallEtaleModelEquivalence B S hS X.1).functor.obj V)).obj
    ((structureRingSheaf B S hS X).over _).property
    ((smallEtaleModelRingedSite B S hS X.1 X.2).O.over V).obj
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O).over
      V).property
    (modelSliceModulesEquiv B S hS X V) (Iso.refl _) ?_ L
  let W : SmallEtaleModel B S hS X.1 := V
  let e := smallEtaleModelEquivalence B S hS X.1
  exact fun M N ↦ DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso
      (J := (SmallEtale.topology B S hS X.1).over (e.functor.obj W))
      (J' := (smallEtaleModelTopology B S hS X.1).over W)
      ((structureSheaf B S hS X.1 X.2).over (e.functor.obj W)).obj
      ((structureRingSheaf B S hS X).over (e.functor.obj W)).property
      (Over.postEquiv (X := W) e).functor M N

/-- The restriction of `E` to the étale chart `c` is represented by a shift of an invertible module,
as in clause (3) of [Stacks, Tag 0FPY]: `E|_c ≅ L[-n]` for an invertible module `L` on `c` and an
integer `n`. -/
def IsInvertibleModuleShiftOnChart (E : DerivedModules B S hS X.1 X.2) (c : SmallEtale B S hS X.1) :
    Prop :=
  ∃ (n : ℤ) (L : Modules.{u, u} B S hS (chartSpace B S hS X c).1 (chartSpace B S hS X c).2),
    IsInvertibleModule (chartSpace B S hS X c) L ∧
      Nonempty ((representedChartDerivedRestriction B S hS X.2 c.obj.left c.obj.hom
        (isEtale_chartToSpace B S hS X c)).obj E ≅ (DerivedCategory.singleFunctor _ n).obj L)

/-- The restriction of `E` to an étale chart `c` is a shift of an invertible module if and only if
its restriction to the slice of the small étale site at `c` is ([Stacks, Tag 04M0]). -/
theorem isInvertibleModuleShiftOnChart_iff_over (E : DerivedModules B S hS X.1 X.2)
    (c : SmallEtale B S hS X.1) :
    IsInvertibleModuleShiftOnChart E c ↔
      ∃ (n : ℤ) (L : SheafOfModules.{u} ((structureRingSheaf B S hS X).over c)),
        DCAG.SheafOfModules.IsInvertible ((structureSheaf B S hS X.1 X.2).over c).obj
            ((structureRingSheaf B S hS X).over c).property L ∧
          Nonempty ((SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X)
            c).mapDerivedCategory.obj E ≅ (DerivedCategory.singleFunctor _ n).obj L) := by
  have := etaleModulePullback_additive.{u, u} B S hS (chartToSpace B S hS X c)
    (isEtale_chartToSpace B S hS X c)
  have := preservesFiniteLimits_etaleModulePullback B S hS (chartToSpace B S hS X c)
    (isEtale_chartToSpace B S hS X c)
  have := preservesFiniteColimits_etaleModulePullback B S hS (chartToSpace B S hS X c)
    (isEtale_chartToSpace B S hS X c)
  let : Abelian (SheafOfModules.{u} ((structureRingSheaf B S hS X).over c)) :=
    SheafOfModules.instAbelian _
  let F : Modules.{u, u} B S hS X.1 X.2 ⥤
      SheafOfModules.{u} ((structureRingSheaf B S hS X).over c) :=
    SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) _
  have : F.Additive := ⟨rfl⟩
  have : PreservesFiniteLimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits _
  have : PreservesFiniteColimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits _
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Modules.{u, u} B S hS
      (chartSpace B S hS X c).1 (chartSpace B S hS X c).2)
      (IsInvertibleModule (chartSpace B S hS X c)) :=
    ⟨fun i _ ↦ DCAG.SheafOfModules.isInvertible_of_iso _ _ i⟩
  exact Functor.exists_mapDerivedCategory_iso_singleFunctor_iff_of_comp_equivalence (F := F)
    (chartModuleSliceEquiv B S hS X c) (chartPullbackSliceIso B S hS X c).symm
    (isInvertibleModule_chartModuleSliceEquiv_iff c) E

/-- For an object `V` of the model of the small étale site of `X`, with étale chart `c`, the
restriction of `E` to `c` is a shift of an invertible module if and only if the restriction of its
transport to the slice of the model at `V` is ([Stacks, Tag 04M0]). -/
theorem isInvertibleModuleShiftOnChart_iff (E : DerivedModules B S hS X.1 X.2)
    (V : (smallEtaleModelRingedSite B S hS X.1 X.2).C) :
    IsInvertibleModuleShiftOnChart E ((smallEtaleModelEquivalence B S hS X.1).functor.obj V) ↔
      ∃ (n : ℤ) (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleModelRingedSite B S hS X.1 X.2).O).over V)),
        RingedSite.InvertibleDerived.IsInvertibleModuleOver
            (smallEtaleModelRingedSite B S hS X.1 X.2) V L ∧
          Nonempty ((RingedSite.InvertibleDerived.restrictDer
            (smallEtaleModelRingedSite B S hS X.1 X.2) V).obj
              ((modelDerivedEquivalence B S hS X.1 X.2).functor.obj E) ≅
                (DerivedCategory.singleFunctor _ n).obj L) := by
  let G := SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleModelRingedSite B S hS X.1 X.2).O) V
  let Φ := (modulesEquivModelModules B S hS X.1 X.2).functor
  have := modulesEquivModelModules_functor_additive B S hS X.1 X.2
  let c := (smallEtaleModelEquivalence B S hS X.1).functor.obj V
  let : Abelian (SheafOfModules.{u} ((structureRingSheaf B S hS X).over c)) :=
    SheafOfModules.instAbelian _
  let F : Modules.{u, u} B S hS X.1 X.2 ⥤
      SheafOfModules.{u} ((structureRingSheaf B S hS X).over c) :=
    SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) _
  have : F.Additive := ⟨rfl⟩
  have : PreservesFiniteLimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits _
  have : PreservesFiniteColimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits _
  have : G.Additive := ⟨rfl⟩
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O).over
        V)) (RingedSite.InvertibleDerived.IsInvertibleModuleOver _ V) :=
    ⟨fun i _ ↦ DCAG.SheafOfModules.isInvertible_of_iso _ _ i⟩
  refine (isInvertibleModuleShiftOnChart_iff_over E _).trans
    ((Functor.exists_mapDerivedCategory_iso_singleFunctor_iff_of_comp_equivalence (F := F)
      (modelSliceModulesEquiv B S hS X V) (modelRestrictionIso B S hS X V).symm
      (isInvertibleModuleOver_modelSliceModulesEquiv_iff V) E).symm.trans ?_)
  exact exists_congr fun n ↦ exists_congr fun L ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i⟩ ↦ ⟨((Functor.mapDerivedCategoryCompIsoOfIso (Iso.refl (Φ ⋙ G))).app E).symm ≪≫ i⟩,
      fun ⟨i⟩ ↦ ⟨(Functor.mapDerivedCategoryCompIsoOfIso (Iso.refl (Φ ⋙ G))).app E ≪≫ i⟩⟩

/-- If `E` is a shift of an invertible module on an étale chart, then it is one on every chart
mapping to it. -/
theorem IsInvertibleModuleShiftOnChart.of_hom {E : DerivedModules B S hS X.1 X.2}
    {c c' : SmallEtale B S hS X.1} (g : c' ⟶ c) (h : IsInvertibleModuleShiftOnChart E c) :
    IsInvertibleModuleShiftOnChart E c' := by
  obtain ⟨n, L, hL, ⟨e⟩⟩ := h
  let q := (SmallEtale.toOver B S hS X.1).map g
  have hq : IsEtale B S hS (representedSpaceMap B S hS q).hom :=
    isEtale_schemeSpaceMap B S hS _ q (etale_toScheme_toOver_map B S hS X.1 g)
  have hw : yoneda.map q ≫ c.obj.hom = c'.obj.hom := CostructuredArrow.w g.hom
  have hχ : IsEtale B S hS (yoneda.map q ≫ c.obj.hom) := hw ▸ isEtale_chartToSpace B S hS X c'
  have hres : ∀ (a b : yoneda.obj c'.obj.left ⟶ X.1) (ha : IsEtale B S hS a)
      (hb : IsEtale B S hS b), a = b →
      Nonempty (representedChartDerivedRestriction B S hS X.2 _ a ha ≅
        representedChartDerivedRestriction B S hS X.2 _ b hb) := by
    rintro a _ _ _ rfl
    exact ⟨Iso.refl _⟩
  obtain ⟨eχ⟩ := hres _ _ (isEtale_chartToSpace B S hS X c') hχ hw.symm
  let ι := representedChartDerivedRestrictionCompIso B S hS X.2 c.obj.hom
    (isEtale_chartToSpace B S hS X c) q hq hχ
  have := etaleModulePullback_additive.{u, u} B S hS (representedSpaceMap B S hS q) hq
  have := preservesFiniteLimits_etaleModulePullback B S hS (representedSpaceMap B S hS q) hq
  have := preservesFiniteColimits_etaleModulePullback B S hS (representedSpaceMap B S hS q) hq
  refine ⟨n, (etaleModulePullback.{u, u} B S hS (representedSpaceMap B S hS q) hq).obj L, ?_,
    ⟨eχ.app E ≪≫ ι.app E ≪≫ (representedDerivedPullback B S hS q hq).mapIso e ≪≫
      ((etaleModulePullback.{u, u} B S hS (representedSpaceMap B S hS q)
        hq).mapDerivedCategorySingleFunctor n).app L⟩⟩
  have : IsInvertibleModule (chartSpace B S hS X c')
      ((modulePullback B S hS (representedSpaceMap B S hS q)).obj L) :=
    isInvertible_modulePullback_obj B S hS (representedSpaceMap B S hS q) L hL
  exact DCAG.SheafOfModules.isInvertible_of_iso _ _
    ((modulePullbackIsoEtaleModulePullback B S hS (representedSpaceMap B S hS q) hq).app L)

/-- The étale charts mapping to `c` on which `E` is a shift of an invertible module. -/
def invertibleModuleShiftSieve (E : DerivedModules B S hS X.1 X.2) (c : SmallEtale B S hS X.1) :
    Sieve c where
  arrows c' _ := IsInvertibleModuleShiftOnChart E c'
  downward_closed h g := h.of_hom g

/-- **An object of `D(𝒪_X)` is invertible if and only if it is étale locally a shift of an
invertible module.**  An object `E` of `D(𝒪_X)` is invertible for the derived tensor product if and
only if every étale chart `c` of `X` is covered by étale charts on which `E` is a shift of an
invertible module.  The small étale site is locally ringed ([Stacks, Tag 04KH], AxiomMath's
`smallEtaleModelRingedSite_isLocallyRinged`), and this is (1) ⇔ (3) of [Stacks, Tag 0FPY] on its
model (AxiomMath's `RingedSite.InvertibleDerived.isInvertibleObject_tfae`). -/
theorem isInvertible_iff_invertibleModuleShiftSieve_mem (E : DerivedModules B S hS X.1 X.2) :
    letI := (smallEtaleDerivedTensorProduct B S hS X).monoidal
    IsInvertible E ↔ ∀ c : SmallEtale B S hS X.1,
      invertibleModuleShiftSieve E c ∈ SmallEtale.topology B S hS X.1 c := by
  let e := smallEtaleModelEquivalence B S hS X.1
  refine (isInvertible_iff_isInvertibleObject_model X E).trans
    ((((RingedSite.InvertibleDerived.isInvertibleObject_tfae
      (X := smallEtaleModelRingedSite B S hS X.1 X.2) _).2.2
        (smallEtaleModelRingedSite_isLocallyRinged B S hS X.1 X.2)).out 1 3).trans ?_)
  refine ⟨fun h c ↦ ?_, fun h U ↦ ?_⟩
  · obtain ⟨T, hT, hT'⟩ := h (e.inverse.obj c)
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_
      ((SmallEtale.topology B S hS X.1).pullback_stable (e.counitInv.app c)
        ((Functor.functorPushforward_mem_iff (G := e.functor)
          (smallEtaleModelTopology B S hS X.1) (SmallEtale.topology B S hS X.1)).2 hT))
    rintro c' g ⟨W, _, k, ⟨V, w, f, hf, rfl⟩, -⟩
    exact ((isInvertibleModuleShiftOnChart_iff E V).2 (hT' f hf)).of_hom (k ≫ e.functor.map w)
  · refine ⟨fun {V} _ ↦ IsInvertibleModuleShiftOnChart E (e.functor.obj V), ?_,
      fun V f hf ↦ (isInvertibleModuleShiftOnChart_iff E V).1 hf⟩
    change Sieve.generate _ ∈ smallEtaleModelTopology B S hS X.1 U
    refine (Functor.functorPushforward_mem_iff (G := e.functor) (smallEtaleModelTopology B S hS X.1)
      (SmallEtale.topology B S hS X.1)).1 ?_
    exact (SmallEtale.topology B S hS X.1).superset_covering (fun c' g hg ↦
      ⟨e.inverse.obj c', e.inverse.map g ≫ e.unitInv.app U, e.counitInv.app c',
        ⟨_, 𝟙 _, _, IsInvertibleModuleShiftOnChart.of_hom (e.counit.app c') hg,
          Category.id_comp _⟩,
        eq_counitInv_comp_map e g⟩) (h (e.functor.obj U))

end AlgebraicGeometry.Space
