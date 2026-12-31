/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/LowDegreeSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.CohomologyOfSheaves.Leray.AbelianSheafSpectralSequence
public import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections
public import Preliminaries.DerivedCategories.RightDerivedDeltaOne
public import Preliminaries.Injectives.Sheaf.AbelianSheavesOnSpace
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The low-degree Leray sequence of abelian sheaves

Let `f : X ⟶ Y` be a continuous map and `F` an abelian sheaf on `X`. The sequence
`0 ⟶ H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)` is exact.

## Main definitions

* `DCAG.Cohomology.LerayLowDegree.abelianSections`: the sections over an open set.
* `DCAG.Cohomology.LerayLowDegree.abelianPushforward`: the direct image.
* `DCAG.Cohomology.LerayLowDegree.abelianCohomology`: cohomology of an open set.
* `DCAG.Cohomology.LerayLowDegree.abelianCohomologyRestriction`: restriction of cohomology classes.
* `DCAG.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData`: the two maps of the sequence with
  their properties.
* `DCAG.Cohomology.LerayLowDegree.abelianEdgeMap`: the map `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)`.
* `DCAG.Cohomology.LerayLowDegree.abelianSecondEdgeMap`: the map `Hⁿ(X, F) ⟶ Γ(Y, Rⁿ f_* F)`.
* `DCAG.Cohomology.LerayLowDegree.abelianLerayLowDegreeData`: these data for `f`.

## Main results

* `DCAG.Cohomology.LerayLowDegree.abelianEdgeMap_injective`: the first map is injective for `n = 1`.
* `DCAG.Cohomology.LerayLowDegree.abelianExact`: the sequence is exact at `H¹(X, F)`.
* `DCAG.Cohomology.LerayLowDegree.abelianSecondEdgeMap_app_eq_zero_iff`: a class of `H¹(X, F)` maps
  to zero in `Γ(Y, R¹ f_* F)` if and only if it is zero on `f⁻¹(V)` for the members `V` of an open
  cover of `Y`.
* `DCAG.Cohomology.LerayLowDegree.abelianSheafEnoughInjectives`: abelian sheaves have enough
  injectives.

## References

* [Stacks Project, Tag 01DG](https://stacks.math.columbia.edu/tag/01DG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace DCAG.Cohomology.LerayLowDegree

/-- Presheaves of abelian groups on a topological space have a sheafification, in every universe
that contains that of the space. -/
theorem abelianSheafHasSheafify (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u v} := by
  let : PreservesLimits (forget AddCommGrpCat.{max u v}) :=
    AddCommGrpCat.forget_preservesLimits
  let : ∀ U : Opens X, Small.{u} ((Opens.grothendieckTopology X).Cover U)ᵒᵖ :=
    fun U ↦ inferInstance
  exact hasSheafifyEssentiallySmallSite (Opens.grothendieckTopology X) AddCommGrpCat

attribute [local instance] abelianSheafHasSheafify

/-- The category of abelian sheaves on a topological space has enough injectives, in every
universe that contains that of the space. -/
@[sga "4 II 6.9" "site of opens of a space",
  sga "4 V 0.1.1" "sheaves on a space"]
instance abelianSheafEnoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :=
  DCAG.Injectives.abelianSheaf_enoughInjectives.{u, v} X

/-- The sections of abelian sheaves over an open subset. -/
abbrev abelianSections (X : TopCat.{u}) (U : Opens X) :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{v}).obj (op U)

/-- Sections over an open subset are an additive functor. -/
instance abelianSections_additive (X : TopCat.{u}) (U : Opens X) :
    (abelianSections.{u, v} X U).Additive := by
  change (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive
  infer_instance

/-- The direct image of abelian sheaves. -/
abbrev abelianPushforward {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{v}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The direct image of abelian sheaves is additive. -/
instance abelianPushforward_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (abelianPushforward.{u, v} f).Additive where
  map_add := by intros; rfl

/-- The cohomology of abelian sheaves over an open subset, as the right derived functor of the
sections. -/
abbrev abelianCohomology (X : TopCat.{u}) (U : Opens X) (n : ℕ) :=
  (abelianSections.{u, max u v} X U).rightDerived n

/-- The restriction of cohomology classes to a smaller open subset. -/
def abelianCohomologyRestriction (X : TopCat.{u}) {U V : Opens X} (h : U ≤ V) (n : ℕ) :
    abelianCohomology.{u, v} X V n ⟶ abelianCohomology.{u, v} X U n :=
  ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}).map
    (homOfLE h).op).rightDerived n

/-- The morphism from the global sections of the `n`-cycles of a complex of sheaves to the
`n`-cycles of the complex of global sections. -/
def abelianSectionsCycles (Y : TopCat.{u})
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}) ℕ)
    (n : ℕ) :
    (abelianSections Y ⊤).obj (K.cycles n) ⟶
      (((abelianSections Y ⊤).mapHomologicalComplex (.up ℕ)).obj K).cycles n :=
  HomologicalComplex.liftCycles _ ((abelianSections Y ⊤).map (K.iCycles n))
    (n + 1) (by simp) (by
      change (abelianSections.{u, max u v} Y ⊤).map (K.iCycles n) ≫
        (abelianSections Y ⊤).map (K.d n (n + 1)) = 0
      rw [← CategoryTheory.Functor.map_comp, K.iCycles_d, CategoryTheory.Functor.map_zero])

/-- The exact sequence `0 ⟶ H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)`, natural in the abelian
sheaf `F`, with its description by injective resolutions and the condition for a class to map to
zero. -/
structure AbelianLerayLowDegreeData {X Y : TopCat.{u}} (f : X ⟶ Y) where
  /-- The map `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)`. -/
  edgeMap (n : ℕ) :
    abelianPushforward.{u, max u v} f ⋙ abelianCohomology.{u, v} Y ⊤ n ⟶
      abelianCohomology.{u, v} X ⊤ n
  /-- Every morphism of resolutions over the augmentations computes it. -/
  edgeMap_eq (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) (n : ℕ)
      (I : InjectiveResolution F)
      (J : InjectiveResolution ((abelianPushforward f).obj F))
      (φ : J.cocomplex ⟶
        ((abelianPushforward f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
      (hφ : J.ι.f 0 ≫ φ.f 0 = (abelianPushforward f).map (I.ι.f 0)) :
    (edgeMap n).app F = (J.isoRightDerivedObj (abelianSections Y ⊤) n).hom ≫
      HomologicalComplex.homologyMap
        (((abelianSections Y ⊤).mapHomologicalComplex (.up ℕ)).map φ) n ≫
          (I.isoRightDerivedObj (abelianSections X ⊤) n).inv
  /-- It is injective for `n = 1`. -/
  edgeMap_injective (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    Function.Injective ((edgeMap 1).app F)
  /-- The map `H¹(X, F) ⟶ Γ(Y, R¹ f_* F)`. -/
  secondEdgeMap : abelianCohomology.{u, v} X ⊤ 1 ⟶
    (abelianPushforward.{u, max u v} f).rightDerived 1 ⋙ abelianSections Y ⊤
  /-- On cycles it is the projection to the cohomology sheaf. -/
  secondEdgeMap_eq (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
      (I : InjectiveResolution F) :
    let K := ((abelianPushforward f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    abelianSectionsCycles Y K 1 ≫
      (((abelianSections Y ⊤).mapHomologicalComplex (.up ℕ)).obj K).homologyπ 1 ≫
        (I.isoRightDerivedObj (abelianSections X ⊤) 1).inv ≫ secondEdgeMap.app F =
      (abelianSections Y ⊤).map (K.homologyπ 1) ≫
        (abelianSections Y ⊤).map (I.isoRightDerivedObj (abelianPushforward f) 1).inv
  /-- The composition of the two maps is zero. -/
  edgeMap_secondEdgeMap (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    (edgeMap 1).app F ≫ secondEdgeMap.app F = 0
  /-- The sequence is exact at `H¹(X, F)`. -/
  exact (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    (ShortComplex.mk ((edgeMap 1).app F) (secondEdgeMap.app F)
      (edgeMap_secondEdgeMap F)).Exact
  /-- A class maps to zero if and only if it is zero locally on `Y`. -/
  secondEdgeMap_eq_zero_iff
      (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
      (ξ : (abelianCohomology.{u, v} X ⊤ 1).obj F) :
    secondEdgeMap.app F ξ = 0 ↔
      ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧
        (abelianCohomologyRestriction X
          (show (Opens.map f).obj V ≤ ⊤ from le_top) 1).app F ξ = 0

section EdgeMap

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

variable [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

/-- The edge map `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)`, natural in `F`, if `f_*` preserves injective objects. -/
def abelianEdgeMap (n : ℕ) :
    abelianPushforward.{u, max u v} f ⋙ abelianCohomology.{u, v} Y ⊤ n ⟶
      abelianCohomology.{u, v} X ⊤ n :=
  RightDerivedEdge.edge (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) n

/-- Let `I` and `J` be injective resolutions of `F` and `f_* F`, and `φ : J ⟶ f_* I` a morphism
over the augmentations. The edge map `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)` is the map that `φ` induces on the
cohomology of the global sections. -/
theorem abelianEdgeMap_eq
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) (n : ℕ)
    (I : InjectiveResolution F)
    (J : InjectiveResolution ((abelianPushforward.{u, max u v} f).obj F))
    (φ : J.cocomplex ⟶
      ((abelianPushforward.{u, max u v} f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
    (hφ : J.ι.f 0 ≫ φ.f 0 = (abelianPushforward.{u, max u v} f).map (I.ι.f 0)) :
    (abelianEdgeMap.{u, v} f n).app F =
      (J.isoRightDerivedObj (abelianSections.{u, max u v} Y ⊤) n).hom ≫
      HomologicalComplex.homologyMap
        (((abelianSections.{u, max u v} Y ⊤).mapHomologicalComplex (.up ℕ)).map φ) n ≫
          (I.isoRightDerivedObj (abelianSections.{u, max u v} X ⊤) n).inv :=
  RightDerivedEdge.edge_app_eq (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) n I J φ hφ

end EdgeMap

/-- The direct image of abelian sheaves preserves injective objects, for coefficients in the
universe of the space. -/
instance abelianPushforward_preservesInjectiveObjects {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (abelianPushforward.{u, u} f).PreservesInjectiveObjects :=
  Leray.pushforward_preservesInjectiveObjects f

/-- Sections over an open subset are a left exact functor. -/
instance abelianSections_preservesFiniteLimits (X : TopCat.{u}) (U : Opens X) :
    PreservesFiniteLimits (abelianSections.{u, v} X U) := by
  change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _)
  infer_instance

section SecondEdgeMap

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The edge map `Hⁿ(X, F) ⟶ Γ(Y, Rⁿ f_* F)`, natural in `F`. -/
def abelianSecondEdgeMap (n : ℕ) :
    abelianCohomology.{u, v} X ⊤ n ⟶
      (abelianPushforward.{u, max u v} f).rightDerived n ⋙ abelianSections.{u, max u v} Y ⊤ :=
  RightDerivedCoEdge.secondEdge (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) n

/-- Let `I` be an injective resolution of `F`. On the global sections of the `n`-cycles of
`f_* I`, the edge map `Hⁿ(X, F) ⟶ Γ(Y, Rⁿ f_* F)` is the projection to the cohomology sheaf. -/
theorem abelianSecondEdgeMap_eq (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
    (I : InjectiveResolution F) :
    letI K := ((abelianPushforward.{u, max u v} f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    abelianSectionsCycles.{u, v} Y K n ≫
      (((abelianSections.{u, max u v} Y ⊤).mapHomologicalComplex (.up ℕ)).obj K).homologyπ n ≫
        (I.isoRightDerivedObj (abelianSections.{u, max u v} X ⊤) n).inv ≫
          (abelianSecondEdgeMap.{u, v} f n).app F =
      (abelianSections.{u, max u v} Y ⊤).map (K.homologyπ n) ≫
        (abelianSections.{u, max u v} Y ⊤).map
          (I.isoRightDerivedObj (abelianPushforward.{u, max u v} f) n).inv :=
  RightDerivedCoEdge.secondEdge_app_eq (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) n I

end SecondEdgeMap

section BothEdgeMaps

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

/-- The edge map `H¹(Y, f_* F) ⟶ H¹(X, F)` is injective. -/
@[sga "3 XXIV 8.5" "injectivity of H¹(S"]
theorem abelianEdgeMap_injective
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    Function.Injective ((abelianEdgeMap.{u, v} f 1).app F) :=
  (AddCommGrpCat.mono_iff_injective _).1
    (RightDerivedCoEdge.mono_edge_app_one (abelianPushforward.{u, max u v} f)
      (abelianSections.{u, max u v} Y ⊤) F)

/-- The composition `H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)` is zero. -/
theorem abelianEdgeMap_comp_abelianSecondEdgeMap
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    (abelianEdgeMap.{u, v} f 1).app F ≫ (abelianSecondEdgeMap.{u, v} f 1).app F = 0 :=
  RightDerivedCoEdge.edge_comp_secondEdge (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) 0 F

end BothEdgeMaps

/-- The direct image of abelian sheaves is left exact. -/
@[sga "4 IV 3.1.2" "special case"]
instance abelianPushforward_preservesFiniteLimits {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (abelianPushforward.{u, max u v} f) := by
  have := ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{max u v}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).rightAdjoint_preservesLimits
  infer_instance

section Exactness

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

/-- The sequence `H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)` is exact. -/
@[sga "3 XXIV 8.5" "exactness at H¹(S',G')"]
theorem abelianExact (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    (ShortComplex.mk ((abelianEdgeMap.{u, v} f 1).app F)
      ((abelianSecondEdgeMap.{u, v} f 1).app F)
      (abelianEdgeMap_comp_abelianSecondEdgeMap.{u, v} f F)).Exact :=
  RightDerivedDeltaOne.exact_edge_secondEdge (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) F

end Exactness

open DCAG.Cohomology.RightDerivedCoEdge DCAG.Cohomology.AbelianHigherDirectImage

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- A class of `H¹(X, F)` maps to zero in `Γ(Y, R¹ f_* F)` if and only if every point of `Y` has
an open neighbourhood `V` such that the class is zero on `f⁻¹(V)`. -/
theorem abelianSecondEdgeMap_app_eq_zero_iff
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
    (ξ : (abelianCohomology.{u, v} X ⊤ 1).obj F) :
    (abelianSecondEdgeMap.{u, v} f 1).app F ξ = 0 ↔
      ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧
        (abelianCohomologyRestriction.{u, v} X
          (show (Opens.map f).obj V ≤ ⊤ from le_top) 1).app F ξ = 0 := by
  set I : InjectiveResolution F := InjectiveResolution.of F
  set K := ((abelianPushforward.{u, max u v} f).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex
  set ζ : (((abelianSections.{u, max u v} Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology 1 :=
    (I.isoRightDerivedObj (abelianSections.{u, max u v} X ⊤) 1).hom ξ
  -- if `a = e ≫ b ≫ g` with `g` an isomorphism, then `a x = 0 ↔ b (e x) = 0`
  have key {A B C D : AddCommGrpCat.{max u v}} {a : A ⟶ D} (e : A ⟶ B) (b : B ⟶ C) (g : C ⟶ D)
      [IsIso g] (h : a = e ≫ b ≫ g) (x : ToType A) : a x = 0 ↔ b (e x) = 0 := by
    subst h
    exact eq_zero_iff_of_isIso g (b (e x))
  have hA : (abelianSecondEdgeMap.{u, v} f 1).app F ξ = 0 ↔
      homologyToMapHomology (abelianSections.{u, max u v} Y ⊤) K 1 ζ = 0 := by
    have h := (Iso.inv_comp_eq _).mp (isoRightDerivedObjComp_inv_comp_secondEdgeApp
      (abelianPushforward.{u, max u v} f) (abelianSections.{u, max u v} Y ⊤) 1 I)
    exact @key _ _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_inv _)) h ξ
  have hC (V : Opens Y) (hV : V ≤ ⊤) :
      ((abelianCohomologyRestriction.{u, v} X
        (show (Opens.map f).obj V ≤ ⊤ from le_top) 1).app F ξ = 0 ↔
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
        (resAb.{u, max u v} hV) (ComplexShape.up ℕ)).app K) 1 ζ = 0) :=
    key _ _ _ (InjectiveResolution.rightDerived_app_eq
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}).map
        (homOfLE (show (Opens.map f).obj V ≤ ⊤ from le_top)).op) I 1) ξ
  refine hA.trans ((homologyToMapHomology_eq_zero_iff K 1 ⊤ ζ).trans ?_)
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · obtain ⟨V, hV, hyV, hz⟩ := h y (by trivial)
    exact ⟨V, hyV, (hC V hV).mpr hz⟩
  · obtain ⟨V, hyV, hz⟩ := h y
    exact ⟨V, le_top, hyV, (hC V le_top).mp hz⟩

/-- The low-degree Leray sequence of a continuous map, if the direct image preserves injective
objects. -/
@[sga "3 XXIV 8.5" "special case"]
def abelianLerayLowDegreeData
    [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects] :
    AbelianLerayLowDegreeData.{u, v} f where
  edgeMap n := abelianEdgeMap.{u, v} f n
  edgeMap_eq F n I J φ hφ := abelianEdgeMap_eq.{u, v} f F n I J φ hφ
  edgeMap_injective F := abelianEdgeMap_injective.{u, v} f F
  secondEdgeMap := abelianSecondEdgeMap.{u, v} f 1
  secondEdgeMap_eq F I := abelianSecondEdgeMap_eq.{u, v} f 1 F I
  edgeMap_secondEdgeMap F := abelianEdgeMap_comp_abelianSecondEdgeMap.{u, v} f F
  exact F := abelianExact.{u, v} f F
  secondEdgeMap_eq_zero_iff F ξ := abelianSecondEdgeMap_app_eq_zero_iff.{u, v} f F ξ

end DCAG.Cohomology.LerayLowDegree
