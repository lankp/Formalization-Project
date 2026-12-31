/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CohomologyOfClosedMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.CompactSubset.FlasqueSoft
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSectionsOfCoeff
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOnSites.DerivedSections.FreeYonedaSections
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# The comparison map for the cohomology of a subset

Let `Z` be a subset of a topological space `X`, and `F` a sheaf of abelian groups on `X`. The maps
`H^p(U, F) ⟶ H^p(Z, F|_Z)` for the open neighbourhoods `U` of `Z` are compatible with the
restriction to a smaller `U`, and give the comparison map of [Stacks, Tag 09V3],

`DCAG.Topology.cohomologyOfClosedMap : colim_{U ⊇ Z open} H^p(U, F) ⟶ H^p(Z, F|_Z)`.

## Main definitions

* `DCAG.Topology.restrictionFunctor`: the restriction of abelian sheaves to `Z`.
* `DCAG.Topology.freeRestrictionMap`: the map from the free abelian sheaf on `Z` to the restriction
  of that on a neighbourhood of `Z`.
* `DCAG.Topology.openNeighborhoodCohomology`: the diagram `U ↦ H^p(U, F)`.
* `DCAG.Topology.cohomologyOfClosedMap`: the comparison map.

## Main results

* `DCAG.Topology.extSectionsAddEquiv_cohomologyOfClosedMap_zero`: in degree zero the comparison map
  is that of sections.
* `DCAG.Topology.cohomologyOfClosedMap_ι_comp`: the comparison map is compatible with the
  composition with an `Ext`-class.

## Implementation notes

The cohomology is Mathlib's `CategoryTheory.Sheaf.cohomologyPresheaf`, the `Ext`-group out of the
free abelian sheaf on an open subset.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [SGA 4, Expose V bis, 4.1.3]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat Abelian
open DCAG.Cohomology.FreeYoneda

namespace DCAG.Topology

universe v u

noncomputable section Naturality

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
variable [HasColimits C] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable {X Y : TopCat.{v}} (f : X ⟶ Y)

/-- The section of an inverse image induced by a section is natural in the sheaf. -/
theorem ambientSection_naturality {F G : Y.Sheaf C} (β : F ⟶ G)
    {U : Opens Y} {V : Opens X} (h : V ≤ (Opens.map f).obj U) :
    ambientSection f F h ≫ ((TopCat.Sheaf.pullback C f).map β).hom.app (op V) =
      β.hom.app (op U) ≫ ambientSection f G h := by
  let J := Opens.grothendieckTopology X
  have hA : ((TopCat.Sheaf.forget C X).mapIso ((TopCat.Sheaf.pullbackIso C f).app F)).inv.app
      (op V) ≫ ((TopCat.Sheaf.pullback C f).map β).hom.app (op V) =
      (sheafifyMap J ((Presheaf.pullback C f).map β.hom)).app (op V) ≫
        ((TopCat.Sheaf.forget C X).mapIso ((TopCat.Sheaf.pullbackIso C f).app G)).inv.app (op V) :=
    congrArg (fun m ↦ m.hom.app (op V)) ((TopCat.Sheaf.pullbackIso C f).inv.naturality β).symm
  have hC : (toSheafify J (inverseImagePresheaf f F)).app (op V) ≫
      (sheafifyMap J ((Presheaf.pullback C f).map β.hom)).app (op V) =
      ((Presheaf.pullback C f).map β.hom).app (op V) ≫
        (toSheafify J (inverseImagePresheaf f G)).app (op V) :=
    congrArg (fun m ↦ m.app (op V))
      (toSheafify_naturality J ((Presheaf.pullback C f).map β.hom)).symm
  have hD : ((Presheaf.pullbackPushforwardAdjunction C f).unit.app F.presheaf).app (op U) ≫
      ((Presheaf.pullback C f).map β.hom).app (op ((Opens.map f).obj U)) =
      β.hom.app (op U) ≫
        ((Presheaf.pullbackPushforwardAdjunction C f).unit.app G.presheaf).app (op U) :=
    congrArg (fun m ↦ m.app (op U))
      ((Presheaf.pullbackPushforwardAdjunction C f).unit.naturality β.hom).symm
  have hE := ((Presheaf.pullback C f).map β.hom).naturality (homOfLE h).op
  dsimp only [ambientSection, sheafPullbackPresheafIso]
  simp only [Category.assoc]
  exact (congrArg (_ ≫ _ ≫ _ ≫ ·) hA).trans <|
    (congrArg (_ ≫ _ ≫ ·) ((reassoc_of% hC) _)).trans <|
    (congrArg (_ ≫ ·) ((reassoc_of% hE) _)).trans ((reassoc_of% hD) _)

/-- `ambientSection_naturality` on elements. -/
theorem ambientSection_naturality_apply {F G : Y.Sheaf C} (β : F ⟶ G)
    {U : Opens Y} {V : Opens X} (h : V ≤ (Opens.map f).obj U)
    (s : ToType (F.presheaf.obj (op U))) :
    ((TopCat.Sheaf.pullback C f).map β).hom.app (op V) (ambientSection f F h s) =
      ambientSection f G h (β.hom.app (op U) s) :=
  by rw [← ConcreteCategory.comp_apply, ambientSection_naturality, ConcreteCategory.comp_apply]

end Naturality

noncomputable section Comparison

variable {X : TopCat.{u}}

/-- Restriction of abelian sheaves to a subset, as a functor. -/
abbrev restrictionFunctor (X : TopCat.{u}) (Z : Set X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{u} :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} (DCAG.subsetInclusion X Z)

/-- The restriction of abelian sheaves to `Z` is additive. -/
instance restrictionFunctor_additive (Z : Set X) :
    (restrictionFunctor X Z).Additive :=
  DCAG.Cohomology.BaseChange.abelianInverseImage_additive (DCAG.subsetInclusion X Z)

/-- The restriction of abelian sheaves to `Z` preserves finite limits. -/
instance restrictionFunctor_preservesFiniteLimits (Z : Set X) :
    PreservesFiniteLimits (restrictionFunctor X Z) :=
  DCAG.Cohomology.BaseChange.abelianInverseImage_preservesFiniteLimits
    (DCAG.subsetInclusion X Z)

/-- The restriction of abelian sheaves to `Z` preserves finite colimits. -/
instance restrictionFunctor_preservesFiniteColimits (Z : Set X) :
    PreservesFiniteColimits (restrictionFunctor X Z) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
    (DCAG.subsetInclusion X Z)).leftAdjoint_preservesColimits.preservesFiniteColimits.{u, u}

section

variable (Z : Set X)

/-- The free abelian sheaf on an open neighbourhood of `Z`, restricted to `Z`, receives a
canonical map from the free abelian sheaf on the whole of `Z`: the one corresponding, under the
identification of morphisms out of a free abelian sheaf with sections, to the section of the
restriction induced by the canonical section of the free abelian sheaf on the neighbourhood. -/
def freeRestrictionMap (U : OpenNhdsSet Z) :
    (freeYoneda (Opens.grothendieckTopology (TopCat.of Z))).obj ⊤ ⟶
      (restrictionFunctor X Z).obj
        ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj) :=
  (sectionsEquiv ⊤ _).symm
    (ambientSection (DCAG.subsetInclusion X Z)
      ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj)
      (top_le_map_openNhdsSet U) (gen U.obj))

/-- The section of the restricted free abelian sheaf corresponding to `freeRestrictionMap` is the
section induced by the canonical section of the free abelian sheaf on the neighbourhood. -/
theorem sectionsEquiv_freeRestrictionMap (U : OpenNhdsSet Z) :
    sectionsEquiv ⊤ _ (freeRestrictionMap Z U) =
      ambientSection (DCAG.subsetInclusion X Z)
        ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj)
        (top_le_map_openNhdsSet U) (gen U.obj) :=
  (sectionsEquiv ⊤ _).apply_symm_apply _

/-- The canonical maps from the free abelian sheaf on `Z` are compatible with shrinking the
neighbourhood. -/
theorem freeRestrictionMap_comp {U V : OpenNhdsSet Z} (h : V.obj ⟶ U.obj) :
    freeRestrictionMap Z V ≫ (restrictionFunctor X Z).map
        ((freeYoneda (Opens.grothendieckTopology X)).map h) =
      freeRestrictionMap Z U := by
  have hgen : ((freeYoneda (Opens.grothendieckTopology X)).map h).hom.app (op V.obj)
        (gen V.obj) =
      ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj).obj.map h.op (gen U.obj) :=
    (sectionsEquiv_eq_app_gen V.obj _ _).symm.trans
      ((congrArg (sectionsEquiv V.obj _) (Category.comp_id _).symm).trans
        (sectionsEquiv_naturality_left h _ (𝟙 _)))
  refine (sectionsEquiv ⊤ _).injective ?_
  rw [sectionsEquiv_naturality, sectionsEquiv_freeRestrictionMap,
    sectionsEquiv_freeRestrictionMap]
  exact (ambientSection_naturality_apply (DCAG.subsetInclusion X Z)
    ((freeYoneda (Opens.grothendieckTopology X)).map h) (top_le_map_openNhdsSet V)
    (gen V.obj)).trans ((congrArg _ hgen).trans
      (ambientSection_map_apply (DCAG.subsetInclusion X Z) _ h _ _ _))

section Map

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- The diagram `U ↦ H^p(U, F)` over the open neighbourhoods of `Z`. -/
def openNeighborhoodCohomology (p : ℕ) : (OpenNhdsSet Z)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (openNhdsSetInclusion Z).op ⋙ F.cohomologyPresheaf p

/-- The comparison at a single open neighbourhood of `Z`: restrict the `Ext`-class along the
exact restriction functor, then pull back along `freeRestrictionMap`. -/
def cohomologyOfClosedMapComp (p : ℕ) (U : OpenNhdsSet Z) :
    Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj) F p →+
      Ext.{u} ((freeYoneda (Opens.grothendieckTopology (TopCat.of Z))).obj ⊤)
        ((restrictionFunctor X Z).obj F) p :=
  ((Ext.mk₀ (freeRestrictionMap Z U)).precomp _ (zero_add p)).comp
    ((restrictionFunctor X Z).mapExtAddHom _ _ p)

/-- `cohomologyOfClosedMapComp` sends `x` to the restriction of `x` composed with the class of
`freeRestrictionMap`. -/
theorem cohomologyOfClosedMapComp_apply (p : ℕ) (U : OpenNhdsSet Z)
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj) F p) :
    cohomologyOfClosedMapComp Z F p U x =
      (Ext.mk₀ (freeRestrictionMap Z U)).comp
        (x.mapExactFunctor (restrictionFunctor X Z)) (zero_add p) :=
  rfl

/-- The comparison maps form a cocone: they are compatible with shrinking the
neighbourhood. -/
theorem cohomologyOfClosedMapComp_naturality (p : ℕ) {U V : OpenNhdsSet Z} (h : V.obj ⟶ U.obj)
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj) F p) :
    cohomologyOfClosedMapComp Z F p V
        ((Ext.mk₀ ((freeYoneda (Opens.grothendieckTopology X)).map h)).comp x (zero_add p)) =
      cohomologyOfClosedMapComp Z F p U x := by
  rw [cohomologyOfClosedMapComp_apply, cohomologyOfClosedMapComp_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc,
    freeRestrictionMap_comp]

/-- The canonical comparison map, from the colimit of the cohomology
over the open neighbourhoods of `Z` to the cohomology of the restriction of `F` to `Z`. -/
def cohomologyOfClosedMap (p : ℕ) :
    colimit (openNeighborhoodCohomology Z F p) ⟶
      (((restrictionFunctor X Z).obj F).cohomologyPresheaf p).obj (op ⊤) :=
  colimit.desc (openNeighborhoodCohomology Z F p)
    { pt := (((restrictionFunctor X Z).obj F).cohomologyPresheaf p).obj (op ⊤)
      ι :=
        { app := fun U ↦ AddCommGrpCat.ofHom (cohomologyOfClosedMapComp Z F p U.unop)
          naturality := by
            intro U V a
            refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            simp only [Functor.const_obj_map]
            exact cohomologyOfClosedMapComp_naturality Z F p
              ((openNhdsSetInclusion Z).map a.unop) x } }

/-- On the class of a neighbourhood, `cohomologyOfClosedMap` is the comparison
`cohomologyOfClosedMapComp` at that neighbourhood. -/
theorem cohomologyOfClosedMap_ι (p : ℕ) (U : (OpenNhdsSet Z)ᵒᵖ)
    (x : ToType ((openNeighborhoodCohomology Z F p).obj U)) :
    cohomologyOfClosedMap Z F p (colimit.ι (openNeighborhoodCohomology Z F p) U x) =
      cohomologyOfClosedMapComp Z F p U.unop x :=
  by rw [← ConcreteCategory.comp_apply, cohomologyOfClosedMap, colimit.ι_desc]; rfl

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{u})] in
/-- Every element of the colimit over the open neighbourhoods of `Z` is represented by a class on
one of them. -/
theorem exists_colimit_ι_openNeighborhoodCohomology (p : ℕ)
    (t : ToType (colimit (openNeighborhoodCohomology Z F p))) :
    ∃ (U : (OpenNhdsSet Z)ᵒᵖ) (x : ToType ((openNeighborhoodCohomology Z F p).obj U)),
      colimit.ι (openNeighborhoodCohomology Z F p) U x = t :=
  Types.jointly_surjective.{u, u} _
    (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit _)) t

section DegreeZero

/-- The comparison in degree zero is the comparison of sections. -/
theorem cohomologyOfClosedMapComp_zero_apply (U : OpenNhdsSet Z)
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.obj) F 0) :
    extSectionsAddEquiv ⊤ ((restrictionFunctor X Z).obj F)
        (cohomologyOfClosedMapComp Z F 0 U x) =
      ambientSection (DCAG.subsetInclusion X Z) F (top_le_map_openNhdsSet U)
        (extSectionsAddEquiv U.obj F x) := by
  have hmap : Ext.addEquiv₀ (x.mapExactFunctor (restrictionFunctor X Z)) =
      (restrictionFunctor X Z).map (Ext.addEquiv₀ x) := by
    refine (Ext.mk₀_bijective _ _).injective ?_
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mapExactFunctor_mk₀, Ext.mk₀_addEquiv₀_apply]
  rw [cohomologyOfClosedMapComp_apply]
  dsimp only [extSectionsAddEquiv, AddEquiv.trans_apply]
  rw [addEquiv₀_mk₀_comp, hmap, sectionsAddEquiv_apply, sectionsAddEquiv_apply,
    sectionsEquiv_naturality, sectionsEquiv_freeRestrictionMap]
  exact (ambientSection_naturality_apply (DCAG.subsetInclusion X Z) _
    (top_le_map_openNhdsSet U) (gen U.obj)).trans
      (congrArg _ (sectionsEquiv_eq_app_gen U.obj F _).symm)

/-- In degree zero the neighbourhood-cohomology diagram is the neighbourhood-sections diagram. -/
def openNeighborhoodCohomologyZeroIso :
    openNeighborhoodCohomology Z F 0 ≅
      (openNhdsSetInclusion Z).op ⋙
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj F :=
  Functor.isoWhiskerLeft (openNhdsSetInclusion Z).op (cohomologyPresheafIsoSections F)

/-- In degree zero, under the identifications of degree-zero cohomology with sections,
`cohomologyOfClosedMap` is the comparison map `subsetSectionsMap` of sections. -/
theorem extSectionsAddEquiv_cohomologyOfClosedMap_zero
    (c : ToType (colimit (openNeighborhoodCohomology Z F 0))) :
    extSectionsAddEquiv ⊤ ((restrictionFunctor X Z).obj F)
        (cohomologyOfClosedMap Z F 0 c) =
      subsetSectionsMap F Z
        ((HasColimit.isoOfNatIso (openNeighborhoodCohomologyZeroIso Z F)).hom c) := by
  obtain ⟨U, x, rfl⟩ := exists_colimit_ι_openNeighborhoodCohomology Z F 0 c
  have hκ : (HasColimit.isoOfNatIso (openNeighborhoodCohomologyZeroIso Z F)).hom
        (colimit.ι (openNeighborhoodCohomology Z F 0) U x) =
      colimit.ι (neighborhoodSections F Z) U
        ((openNeighborhoodCohomologyZeroIso Z F).hom.app U x) :=
    by rw [← ConcreteCategory.comp_apply, HasColimit.ι_isoOfNatIso_hom,
      ConcreteCategory.comp_apply]; rfl
  rw [cohomologyOfClosedMap_ι, hκ]
  exact (cohomologyOfClosedMapComp_zero_apply Z F U.unop x).trans
    ((congrArg (ambientSection (DCAG.subsetInclusion X Z) F
      (top_le_map_openNhdsSet U.unop))
        (cohomologyPresheafIsoSections_hom_app_apply F U.unop.obj x).symm).trans
      (subsetSectionsMap_ι F Z U _).symm)

end DegreeZero

end Map

section DimensionShift

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{u})]

/-- The comparison map is compatible with postcomposition by an `Ext`-class. -/
theorem cohomologyOfClosedMap_ι_comp
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {m : ℕ}
    (β : Ext.{u} F G m) (p q : ℕ) (hpq : p + m = q) (U : (OpenNhdsSet Z)ᵒᵖ)
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) F p) :
    cohomologyOfClosedMap Z G q
        (colimit.ι (openNeighborhoodCohomology Z G q) U (x.comp β hpq)) =
      (cohomologyOfClosedMap Z F p
          (colimit.ι (openNeighborhoodCohomology Z F p) U x)).comp
        (β.mapExactFunctor (restrictionFunctor X Z)) hpq := by
  refine (cohomologyOfClosedMap_ι Z G q U (x.comp β hpq)).trans (Eq.trans ?_
    (congrArg (fun t ↦ Ext.comp t (β.mapExactFunctor (restrictionFunctor X Z)) hpq)
      (cohomologyOfClosedMap_ι Z F p U x).symm))
  rw [cohomologyOfClosedMapComp_apply, cohomologyOfClosedMapComp_apply,
    Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc (Ext.mk₀ (freeRestrictionMap Z U.unop))
    (x.mapExactFunctor (restrictionFunctor X Z))
    (β.mapExactFunctor (restrictionFunctor X Z)) (zero_add p) hpq
    (show 0 + p + m = q by lia)).symm

end DimensionShift

end

end Comparison

end DCAG.Topology

end
