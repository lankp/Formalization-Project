/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SerreClass
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.CoherentDerivedComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# The bounded above derived category of coherent modules

For an algebraic space `X`, the inclusion `coh(X) ⥤ Qcoh(X)` induces a functor
`D⁻(coh(X)) ⥤ D⁻_{coh(X)}(Qcoh(X))` to the bounded above objects of `D(Qcoh(X))` with coherent
cohomology.  If `X` is Noetherian, it is an equivalence ([Lan26g, Lemma 4.6]).

## Main definitions

* `DCAG.AlgebraicSpace.cohToQcohDerivedMinus`: the functor
  `D⁻(coh(X)) ⥤ D⁻_{coh(X)}(Qcoh(X))`.

## Main results

* `DCAG.AlgebraicSpace.isEquivalence_cohToQcohDerivedMinus`: the derived category `D⁻` of the
  coherent modules is the subcategory of `D⁻(Qcoh(X))` with coherent cohomology ([Lan26g, Lemma
  4.6]).

## References

* [Lan26g]
* [Stacks Project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (X : AlgebraicSpaces B S hS)

/-- The functor `D⁻(coh(X)) ⥤ D(Qcoh(X))` induced by the inclusion `coh(X) ⥤ Qcoh(X)`. -/
def cohDerivedMinusInclusion :
    DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.1 X.2) :=
  DerivedCategory.Minus.ι ⋙ (cohToQcoh X).mapDerivedCategory

/-- The functor `D⁻(coh(X)) ⥤ D(Qcoh(X))` takes its values in `D⁻_{coh(X)}(Qcoh(X))`: the image of a
bounded above complex of coherent modules is bounded above and has coherent cohomology. -/
theorem derivedCategoryBMinus_cohDerivedMinusInclusion_obj
    (K : DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2)) :
    DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X) ((cohDerivedMinusInclusion X).obj K) :=
  ⟨(DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff (cohToQcoh X) K.obj).2
      ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE K.obj).2 K.property),
    fun n ↦ (cohInQcoh X).prop_of_iso
      (((cohToQcoh X).mapDerivedCategoryHomologyIso n).app K.obj).symm
      ((DerivedCategory.homologyFunctor _ n).obj K.obj).property⟩

/-- The functor `D⁻(coh(X)) ⥤ D⁻_{coh(X)}(Qcoh(X))` induced by the inclusion
`coh(X) ⥤ Qcoh(X)`: a bounded above complex of coherent modules, seen as a complex of
quasi-coherent modules, is bounded above with coherent cohomology. -/
def cohToQcohDerivedMinus :
    DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
      (DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X)).lift (cohDerivedMinusInclusion X)
    (derivedCategoryBMinus_cohDerivedMinusInclusion_obj X)

/-- The functor from `coh(X)` to the full subcategory of the coherent objects of `Qcoh(X)`. -/
def cohToCohInQcoh :
    CoherentModules.{u, u} B S hS X.1 X.2 ⥤ (cohInQcoh X).FullSubcategory :=
  (cohInQcoh X).lift (cohToQcoh X) fun M ↦ M.property

instance : (cohToCohInQcoh X).Full where
  map_surjective f := ⟨ObjectProperty.homMk f.hom.hom, ObjectProperty.hom_ext _ rfl⟩

instance : (cohToCohInQcoh X).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (congrArg (fun q ↦ q.hom.hom) h)

instance : (cohToCohInQcoh X).EssSurj where
  mem_essImage Y := ⟨⟨Y.obj.obj, Y.property⟩, ⟨ObjectProperty.isoMk _
    (ObjectProperty.isoMk _ (Iso.refl Y.obj.obj))⟩⟩

instance : (cohToCohInQcoh X).IsEquivalence where

section LocallyNoetherian

variable [Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)]

instance : PreservesFiniteLimits (cohInQcoh X).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

instance : PreservesFiniteColimits (cohInQcoh X).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

/-- The equivalence between `coh(X)` and the full subcategory of the coherent objects of
`Qcoh(X)`, for a locally Noetherian algebraic space `X`. -/
def cohEquivCohInQcoh :
    CoherentModules.{u, u} B S hS X.1 X.2 ≌ (cohInQcoh X).FullSubcategory :=
  (cohToCohInQcoh X).asEquivalence

instance : (cohEquivCohInQcoh X).functor.Additive where
  map_add := rfl

instance : (cohEquivCohInQcoh X).functor.mapDerivedCategory.IsEquivalence :=
  DCAG.Injectives.mapDerivedCategory_isEquivalence _

/-- The equivalence between `D⁻(coh(X))` and the bounded above derived category of the full
subcategory of the coherent objects of `Qcoh(X)`, induced by `cohEquivCohInQcoh`. -/
def cohDerivedMinusEquivCohInQcoh :
    DerivedCategory.Minus (CoherentModules.{u, u} B S hS X.1 X.2) ≌
      DerivedCategory.Minus (cohInQcoh X).FullSubcategory :=
  Equivalence.congrFullSubcategory (cohEquivCohInQcoh X).functor.mapDerivedCategory.asEquivalence
    (by
      ext K
      exact exists_congr fun n ↦
        Functor.isLE_mapDerivedCategory_obj_iff (cohEquivCohInQcoh X) K n)

/-- The functor `D⁻(coh(X)) ⥤ D(Qcoh(X))` factors through the equivalence
`cohDerivedMinusEquivCohInQcoh` and the functor induced by the inclusion of the coherent objects
of `Qcoh(X)`. -/
def cohDerivedMinusEquivCohInQcohCompIso :
    (cohDerivedMinusEquivCohInQcoh X).functor ⋙
        (DerivedCategory.Minus.ι ⋙ (cohInQcoh X).ι.mapDerivedCategory) ≅
      cohDerivedMinusInclusion X :=
  Functor.isoWhiskerLeft DerivedCategory.Minus.ι
    (Dualizing.mapDerivedCategoryCompNatIso
      (F := (cohEquivCohInQcoh X).functor)
      (G := (cohInQcoh X).ι) (H := cohToQcoh X) (Iso.refl _))

variable {X} (hqc : IsQuasiCompactSpace B S hS X.1)
  (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)

include hqc hqs

/-- Let `X` be a locally Noetherian algebraic space that is quasi-compact and quasi-separated. The
functor `D⁻(coh(X)) ⥤ D(Qcoh(X))` is full. -/
theorem full_cohDerivedMinusInclusion : (cohDerivedMinusInclusion X).Full :=
  have := (ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory
    (cohInQcoh X) (exists_cohInQcoh_epi_comp hqc hqs)).1
  Functor.Full.of_iso (cohDerivedMinusEquivCohInQcohCompIso X)

/-- Let `X` be a locally Noetherian algebraic space that is quasi-compact and quasi-separated. The
functor `D⁻(coh(X)) ⥤ D(Qcoh(X))` is faithful. -/
theorem faithful_cohDerivedMinusInclusion : (cohDerivedMinusInclusion X).Faithful :=
  have := (ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory
    (cohInQcoh X) (exists_cohInQcoh_epi_comp hqc hqs)).2.1
  Functor.Faithful.of_iso (cohDerivedMinusEquivCohInQcohCompIso X)

/-- The essential image of `D⁻(coh(X)) ⥤ D(Qcoh(X))` consists of the bounded above objects
with coherent cohomology. -/
theorem essImage_cohDerivedMinusInclusion
    (Y : DerivedCategory (QuasicoherentSheaves.{u, u} B S hS X.1 X.2)) :
    (cohDerivedMinusInclusion X).essImage Y ↔
      DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X) Y := by
  have hff := (ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory
    (cohInQcoh X) (exists_cohInQcoh_epi_comp hqc hqs)).2.2 Y
  refine ⟨fun ⟨K, ⟨e⟩⟩ ↦ ?_, fun hY ↦ ?_⟩
  · have h := hff.1 ⟨(cohDerivedMinusEquivCohInQcoh X).functor.obj K,
      ⟨(cohDerivedMinusEquivCohInQcohCompIso X).app K ≪≫ e⟩⟩
    exact ⟨(DerivedCategoryB.isBoundedAbove_iff_exists_isLE Y).2 h.1, h.2⟩
  · obtain ⟨K, ⟨eK⟩⟩ := hff.2 ⟨(DerivedCategoryB.isBoundedAbove_iff_exists_isLE Y).1 hY.1, hY.2⟩
    exact ⟨(cohDerivedMinusEquivCohInQcoh X).inverse.obj K,
      ⟨((cohDerivedMinusEquivCohInQcohCompIso X).app _).symm ≪≫
        (DerivedCategory.Minus.ι ⋙ (cohInQcoh X).ι.mapDerivedCategory).mapIso
          ((cohDerivedMinusEquivCohInQcoh X).counitIso.app K) ≪≫ eK⟩⟩

end LocallyNoetherian

variable {X} in
/-- **Lemma 4.6** (`lem:enhanced_bounded_above_equivalence`): for a Noetherian algebraic space
`X`, the functor `D⁻(coh(X)) ⥤ D⁻_{coh(X)}(Qcoh(X))` is an equivalence.

Source statement: Let $X$ be a Noetherian algebraic space.  Then the functor
$D^-(\operatorname{coh}(X)) \to D^-_{\operatorname{coh}(X)}(\operatorname{Qcoh}(X))$ is an
equivalence.

The coherent modules are a Serre subcategory of `Qcoh(X)` (`isSerreClass_cohInQcoh`) with
enough subobjects (`exists_cohInQcoh_epi_comp`), so the claim is AxiomMath's
`ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory` (Stacks 0FCL). -/
@[paper Lan26g "lem:enhanced_bounded_above_equivalence"]
theorem isEquivalence_cohToQcohDerivedMinus
    (hX : Space.IsNoetherian B S hS X.1) :
    (cohToQcohDerivedMinus X).IsEquivalence :=
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have := full_cohDerivedMinusInclusion hX.1 hX.2.1
  have := faithful_cohDerivedMinusInclusion hX.1 hX.2.1
  { full.map_surjective f :=
      (cohDerivedMinusInclusion X).map_surjective f.hom |>.imp fun _ hg ↦
        ObjectProperty.hom_ext _ hg
    faithful.map_injective h :=
      (cohDerivedMinusInclusion X).map_injective (congrArg (fun q ↦ q.hom) h)
    essSurj.mem_essImage K :=
      have ⟨Y, ⟨e⟩⟩ := (essImage_cohDerivedMinusInclusion hX.1 hX.2.1 K.obj).2 K.property
      ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩ }

end DCAG.AlgebraicSpace
