/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictHenselizationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
import Preliminaries.SetTheory.FiniteType

/-!
# The strict henselization as the limit of étale neighbourhoods

## Main definitions

* `AlgebraicGeometry.EtaleNeighborhoodAffineIndex`: a small index category of affine étale
  neighbourhoods of a geometric point, initial among all of them.
* `AlgebraicGeometry.strictHenselizationIsoLimit`,
  `AlgebraicGeometry.strictHenselizationConeIsLimit`: the strict henselization is the limit of the
  étale neighbourhoods.
* `AlgebraicGeometry.strictHenselizationAffineConeIsLimit`: it is the limit of the small family.

## Main results

* `AlgebraicGeometry.etaleNeighborhoodAffineLimitSectionsRingCatIso_π_appTop`: the pullback of a
  function on an étale neighbourhood to the limit is its germ.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The functor from étale neighbourhoods of a geometric point to schemes. -/
abbrev etaleNeighborhoodDiagram : (geometricPointFiber B S hS s).Elements ⥤ Scheme.{u} :=
  Functor.Elements.π (geometricPointFiber B S hS s) ⋙ SmallEtale.toScheme B S hS

/-- The functor from étale neighbourhoods of a geometric point to rings, `U ↦ Γ(U, 𝒪_U)`. -/
abbrev etaleNeighborhoodSections :
    (geometricPointFiber B S hS s).Elementsᵒᵖ ⥤ CommRingCat.{u} :=
  (etaleNeighborhoodDiagram B S hS s).op ⋙ Scheme.Γ

/-- The scheme `S` as an étale neighbourhood. -/
def geometricPointBaseNeighborhood : (geometricPointFiber B S hS s).Elements :=
  Functor.elementsMk (geometricPointFiber B S hS s)
    ⟨Over.mk (𝟙 (B.obj S hS)), (inferInstance : Etale (𝟙 S))⟩ ⟨s.hom, by simp⟩

/-- The scheme `S` is the final étale neighbourhood. -/
def isTerminalGeometricPointBaseNeighborhood :
    IsTerminal (geometricPointBaseNeighborhood B S hS s) := by
  refine IsTerminal.ofUniqueHom (fun U ↦ ⟨ObjectProperty.homMk
    (Over.homMk U.1.obj.hom (Category.comp_id _)), Subtype.ext U.2.2⟩) (fun U f ↦ ?_)
  apply Functor.Elements.hom_ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact Over.w ((SmallEtale.inclusion B S hS).map f.1)

/-- Every étale neighbourhood has a refinement by an affine one. -/
theorem exists_affine_etaleNeighborhood (U : (geometricPointFiber B S hS s).Elements) :
    ∃ V : (geometricPointFiber B S hS s).Elements,
      IsAffine ((SmallEtale.toScheme B S hS).obj V.1) ∧ Nonempty (V ⟶ U) := by
  obtain ⟨R, j, hj, y, hy⟩ : ∃ (R : CommRingCat.{u})
      (j : Spec R ⟶ (SmallEtale.toScheme B S hS).obj U.1)
      (_ : IsOpenImmersion j) (y : s.source ⟶ Spec R), y ≫ j = U.2.1 := by
    obtain ⟨R, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := U.2.1.base (default : s.source)) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j U.2.1 ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  have hR : B.Contains (Spec R) :=
    (Scheme.size_le_of_locallyOfFiniteType (j ≫ B.inclusion.map U.1.obj.hom)).trans_lt hS
  let V : SmallEtale B S hS :=
    ⟨Over.mk (ObjectProperty.homMk (j ≫ B.inclusion.map U.1.obj.hom) :
      B.obj (Spec R) hR ⟶ B.obj S hS), (inferInstance : Etale (j ≫ B.inclusion.map U.1.obj.hom))⟩
  have hyS : y ≫ j ≫ B.inclusion.map U.1.obj.hom = s.hom := by
    rw [← Category.assoc, hy]
    exact U.2.2
  refine ⟨Functor.elementsMk (geometricPointFiber B S hS s) V ⟨y, hyS⟩,
    (inferInstance : IsAffine (Spec R)), ⟨⟨ObjectProperty.homMk
    (Over.homMk (ObjectProperty.homMk j) ?_), Subtype.ext hy⟩⟩⟩
  apply ObjectProperty.hom_ext
  rfl

/-- There is a small full subcategory of affine étale neighbourhoods such that every étale
neighbourhood has a refinement in it. -/
theorem exists_smallAffineEtaleNeighborhoodIndex :
    ∃ (A : Type u) (_ : SmallCategory A) (q : A ⥤ (geometricPointFiber B S hS s).Elements)
      (_ : q.Full) (_ : q.Faithful),
      (∀ U, ∃ a, Nonempty (q.obj a ⟶ U)) ∧
      ∀ a, IsAffine ((etaleNeighborhoodDiagram B S hS s).obj (q.obj a)) := by
  obtain ⟨T, hT, hTw⟩ := InitiallySmall.exists_small_weakly_initial_set.{u}
    (geometricPointFiber B S hS s).Elements
  have : Small.{u} T := hT
  choose V hVa hVm using fun t : T ↦ exists_affine_etaleNeighborhood B S hS s t.1
  let s₀ : Set (geometricPointFiber B S hS s).Elements := Set.range V
  have haff : ∀ W ∈ s₀, IsAffine ((SmallEtale.toScheme B S hS).obj W.1) :=
    Set.forall_mem_range.2 hVa
  let e := equivSmallModel.{u} (ObjectProperty.FullSubcategory (· ∈ s₀))
  refine ⟨SmallModel.{u} (ObjectProperty.FullSubcategory (· ∈ s₀)), inferInstance,
    e.inverse ⋙ ObjectProperty.ι (· ∈ s₀), inferInstance, inferInstance, fun U ↦ ?_,
    fun a ↦ haff _ (e.inverse.obj a).2⟩
  obtain ⟨t, ht, ⟨f⟩⟩ := hTw U
  exact ⟨e.functor.obj ⟨V ⟨t, ht⟩, Set.mem_range_self _⟩,
    ⟨(ObjectProperty.ι (· ∈ s₀)).map (e.unitIso.app _).inv ≫ (hVm ⟨t, ht⟩).some ≫ f⟩⟩

/-- A small index category of affine étale neighbourhoods. -/
def EtaleNeighborhoodAffineIndex : Type u :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS s).choose

/-- The category structure of `EtaleNeighborhoodAffineIndex`. -/
instance instSmallCategoryEtaleNeighborhoodAffineIndex :
    SmallCategory (EtaleNeighborhoodAffineIndex B S hS s) :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS s).choose_spec.choose

/-- The functor from the small index category to étale neighbourhoods. -/
def etaleNeighborhoodAffineInclusion :
    EtaleNeighborhoodAffineIndex B S hS s ⥤ (geometricPointFiber B S hS s).Elements :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS s).choose_spec.choose_spec.choose

/-- The functor from the small index category to étale neighbourhoods is full. -/
instance full_etaleNeighborhoodAffineInclusion :
    (etaleNeighborhoodAffineInclusion B S hS s).Full :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS
    s).choose_spec.choose_spec.choose_spec.choose

/-- The functor from the small index category to étale neighbourhoods is faithful. -/
instance faithful_etaleNeighborhoodAffineInclusion :
    (etaleNeighborhoodAffineInclusion B S hS s).Faithful :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS
    s).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Every étale neighbourhood has a refinement in the small family. -/
theorem etaleNeighborhoodAffineIndex_weaklyInitial
    (U : (geometricPointFiber B S hS s).Elements) :
    ∃ a, Nonempty ((etaleNeighborhoodAffineInclusion B S hS s).obj a ⟶ U) :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS
    s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 U

/-- The functor from the small index category to schemes. -/
abbrev etaleNeighborhoodAffineDiagram :
    EtaleNeighborhoodAffineIndex B S hS s ⥤ Scheme.{u} :=
  etaleNeighborhoodAffineInclusion B S hS s ⋙ etaleNeighborhoodDiagram B S hS s

/-- The étale neighbourhoods of the small family are affine. -/
instance isAffine_etaleNeighborhoodAffineDiagram_obj (a : EtaleNeighborhoodAffineIndex B S hS s) :
    IsAffine ((etaleNeighborhoodAffineDiagram B S hS s).obj a) :=
  (exists_smallAffineEtaleNeighborhoodIndex B S hS
    s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 a

/-- The small index category is cofiltered. -/
instance isCofiltered_etaleNeighborhoodAffineIndex :
    IsCofiltered (EtaleNeighborhoodAffineIndex B S hS s) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (etaleNeighborhoodAffineInclusion B S hS s)
    (etaleNeighborhoodAffineIndex_weaklyInitial B S hS s)

/-- The functor from the small index category to étale neighbourhoods is initial. -/
instance initial_etaleNeighborhoodAffineInclusion :
    (etaleNeighborhoodAffineInclusion B S hS s).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
    (etaleNeighborhoodAffineInclusion B S hS s)
    (etaleNeighborhoodAffineIndex_weaklyInitial B S hS s)

/-- The étale neighbourhoods of a geometric point have a limit in schemes. -/
instance hasLimit_etaleNeighborhoodDiagram :
    HasLimit (etaleNeighborhoodDiagram B S hS s) :=
  Functor.Initial.hasLimit_of_comp (etaleNeighborhoodAffineInclusion B S hS s)

/-- The limit of the small family of affine étale neighbourhoods is affine. -/
instance isAffine_limit_etaleNeighborhoodAffineDiagram :
    IsAffine (limit (etaleNeighborhoodAffineDiagram B S hS s)) := by
  obtain ⟨a⟩ := IsCofiltered.nonempty (C := EtaleNeighborhoodAffineIndex B S hS s)
  have := isAffineHom_π_app (etaleNeighborhoodAffineDiagram B S hS s)
    (limit.cone _) (limit.isLimit _) a
  exact isAffine_of_isAffineHom
    ((limit.cone (etaleNeighborhoodAffineDiagram B S hS s)).π.app a)

/-- The ring of functions on the limit of the small family is the colimit of the rings of functions
on all étale neighbourhoods. -/
def etaleNeighborhoodAffineLimitSectionsIso :
    Γ(limit (etaleNeighborhoodAffineDiagram B S hS s), ⊤) ≅
      colimit (etaleNeighborhoodSections B S hS s) :=
  ((nonempty_isColimit_Γ_mapCocone (etaleNeighborhoodAffineDiagram B S hS s)
        (limit.cone _) (limit.isLimit _)).some.coconePointUniqueUpToIso
      (colimit.isColimit ((etaleNeighborhoodAffineDiagram B S hS s).op ⋙ Scheme.Γ))).trans
    (Functor.Final.colimitIso (etaleNeighborhoodAffineInclusion B S hS s).op
      (etaleNeighborhoodSections B S hS s))

/-- The étale local ring is the colimit of the rings of functions on étale neighbourhoods. -/
def etaleLocalRingIsoColimitSections :
    (forget₂ CommRingCat RingCat).obj (colimit (etaleNeighborhoodSections B S hS s)) ≅
      etaleLocalRing B S hS s :=
  ((forget₂ CommRingCat RingCat).mapIso
      (Functor.Final.colimitIso (etaleNeighborhoodAffineInclusion B S hS s).op
        (etaleNeighborhoodSections B S hS s)).symm).trans
    ((preservesColimitIso (forget₂ CommRingCat RingCat)
        ((etaleNeighborhoodAffineInclusion B S hS s).op ⋙
          etaleNeighborhoodSections B S hS s)).trans
      (Functor.Final.colimitIso (etaleNeighborhoodAffineInclusion B S hS s).op
        (etaleNeighborhoodSections B S hS s ⋙ forget₂ CommRingCat RingCat)))

/-- The ring of functions on the limit of the small family is the étale local ring, in `RingCat`. -/
def etaleNeighborhoodAffineLimitSectionsRingCatIso :
    (forget₂ CommRingCat RingCat).obj
        Γ(limit (etaleNeighborhoodAffineDiagram B S hS s), ⊤) ≅ etaleLocalRing B S hS s :=
  ((forget₂ CommRingCat RingCat).mapIso
      (etaleNeighborhoodAffineLimitSectionsIso B S hS s)).trans
    (etaleLocalRingIsoColimitSections B S hS s)

/-- The ring of functions on the limit of the small family is the étale local ring. -/
def etaleNeighborhoodAffineLimitRingEquiv :
    Γ(limit (etaleNeighborhoodAffineDiagram B S hS s), ⊤) ≃+* etaleLocalRing B S hS s :=
  Iso.ringCatIsoToRingEquiv (etaleNeighborhoodAffineLimitSectionsRingCatIso B S hS s)

/-- The structure morphisms of a colimit and of its restriction along a final functor. -/
private theorem comp_comp_colimitIso_hom_of_comp_eq {C J K : Type*} [Category C] [Category J]
    [Category K] (q : J ⥤ K) [q.Final] (G : K ⥤ C) [HasColimit G]
    {X : C} {j : J} {x : (q ⋙ G).obj j ⟶ X} {g : X ⟶ colimit (q ⋙ G)}
    (h : x ≫ g = colimit.ι (q ⋙ G) j) :
    x ≫ g ≫ (Functor.Final.colimitIso q G).hom = colimit.ι G (q.obj j) := by
  rw [← Category.assoc, h, Functor.Final.ι_colimitIso_hom]

/-- `etaleNeighborhoodAffineLimitSectionsIso` respects the maps from the functions on an étale
neighbourhood. -/
theorem etaleNeighborhoodAffineLimitSectionsIso_π_appTop
    (a : EtaleNeighborhoodAffineIndex B S hS s) :
    ((limit.cone (etaleNeighborhoodAffineDiagram B S hS s)).π.app a).appTop ≫
        (etaleNeighborhoodAffineLimitSectionsIso B S hS s).hom =
      colimit.ι (etaleNeighborhoodSections B S hS s)
        (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a)) :=
  comp_comp_colimitIso_hom_of_comp_eq (etaleNeighborhoodAffineInclusion B S hS s).op
    (etaleNeighborhoodSections B S hS s)
    ((IsColimit.comp_coconePointUniqueUpToIso_hom
      (nonempty_isColimit_Γ_mapCocone (etaleNeighborhoodAffineDiagram B S hS s)
        (limit.cone _) (limit.isLimit _)).some
      (colimit.isColimit ((etaleNeighborhoodAffineDiagram B S hS s).op ⋙ Scheme.Γ)) (op a)).trans
      (congrFun (colimit.cocone_ι
        (F := (etaleNeighborhoodAffineDiagram B S hS s).op ⋙ Scheme.Γ)) (op a)))

/-- `etaleLocalRingIsoColimitSections` respects the maps from the functions on an étale
neighbourhood. -/
theorem etaleLocalRingIsoColimitSections_ι (a : EtaleNeighborhoodAffineIndex B S hS s) :
    (forget₂ CommRingCat RingCat).map (colimit.ι (etaleNeighborhoodSections B S hS s)
          (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a))) ≫
        (etaleLocalRingIsoColimitSections B S hS s).hom =
      colimit.ι (etaleNeighborhoodSections B S hS s ⋙ forget₂ CommRingCat RingCat)
        (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a)) := by
  set F := forget₂ CommRingCat RingCat.{u}
  set q := (etaleNeighborhoodAffineInclusion B S hS s).op
  set G := etaleNeighborhoodSections B S hS s
  refine (Category.assoc _ _ _).symm.trans (comp_comp_colimitIso_hom_of_comp_eq q (G ⋙ F) ?_)
  rw [Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp]
  exact (congrArg (F.map · ≫ (preservesColimitIso F (q ⋙ G)).hom)
    (Functor.Final.ι_colimitIso_inv q G (op a))).trans (ι_preservesColimitIso_hom F (q ⋙ G) (op a))

/-- The pullback of a function on an étale neighbourhood to the limit is its germ in the étale local
ring. -/
theorem etaleNeighborhoodAffineLimitSectionsRingCatIso_π_appTop
    (a : EtaleNeighborhoodAffineIndex B S hS s) :
    (forget₂ CommRingCat RingCat).map
        ((limit.cone (etaleNeighborhoodAffineDiagram B S hS s)).π.app a).appTop ≫
      (etaleNeighborhoodAffineLimitSectionsRingCatIso B S hS s).hom =
      colimit.ι (etaleNeighborhoodSections B S hS s ⋙ forget₂ CommRingCat RingCat)
        (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a)) := by
  rw [etaleNeighborhoodAffineLimitSectionsRingCatIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc, ← Functor.map_comp, etaleNeighborhoodAffineLimitSectionsIso_π_appTop]
  exact etaleLocalRingIsoColimitSections_ι B S hS s a

/-- The strict henselization is the limit of the small family of affine étale neighbourhoods. -/
def strictHenselizationIsoAffineLimit :
    strictHenselization B S hS s ≅ limit (etaleNeighborhoodAffineDiagram B S hS s) :=
  (Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso (etaleNeighborhoodAffineLimitRingEquiv B S hS s)).op).trans
    (limit (etaleNeighborhoodAffineDiagram B S hS s)).isoSpec.symm

/-- The strict henselization is the limit of all étale neighbourhoods. -/
def strictHenselizationIsoLimit :
    strictHenselization B S hS s ≅ limit (etaleNeighborhoodDiagram B S hS s) :=
  (strictHenselizationIsoAffineLimit B S hS s).trans
    (Functor.Initial.limitIso (etaleNeighborhoodAffineInclusion B S hS s)
      (etaleNeighborhoodDiagram B S hS s))

/-- The strict henselization as a cone over the étale neighbourhoods. -/
def strictHenselizationCone : Cone (etaleNeighborhoodDiagram B S hS s) :=
  (limit.cone (etaleNeighborhoodDiagram B S hS s)).extend
    (strictHenselizationIsoLimit B S hS s).hom

/-- The vertex of `strictHenselizationCone` is the strict henselization. -/
@[simp]
theorem strictHenselizationCone_pt :
    (strictHenselizationCone B S hS s).pt = strictHenselization B S hS s :=
  rfl

/-- `strictHenselizationCone` is a limit cone. -/
def strictHenselizationConeIsLimit : IsLimit (strictHenselizationCone B S hS s) :=
  IsLimit.extendIso (strictHenselizationIsoLimit B S hS s).hom
    (limit.isLimit (etaleNeighborhoodDiagram B S hS s))

/-- The strict henselization as a cone over the small family of affine étale neighbourhoods. -/
def strictHenselizationAffineCone : Cone (etaleNeighborhoodAffineDiagram B S hS s) :=
  (strictHenselizationCone B S hS s).whisker (etaleNeighborhoodAffineInclusion B S hS s)

/-- The vertex of `strictHenselizationAffineCone` is the strict henselization. -/
@[simp]
theorem strictHenselizationAffineCone_pt :
    (strictHenselizationAffineCone B S hS s).pt = strictHenselization B S hS s :=
  rfl

/-- `strictHenselizationAffineCone` is a limit cone. -/
def strictHenselizationAffineConeIsLimit : IsLimit (strictHenselizationAffineCone B S hS s) :=
  (Functor.Initial.isLimitWhiskerEquiv (etaleNeighborhoodAffineInclusion B S hS s)
    (strictHenselizationCone B S hS s)).symm (strictHenselizationConeIsLimit B S hS s)

/-- The morphisms of `strictHenselizationAffineCone` in terms of the projections of the limit. -/
theorem strictHenselizationAffineCone_π_app (a : EtaleNeighborhoodAffineIndex B S hS s) :
    (strictHenselizationAffineCone B S hS s).π.app a =
      (strictHenselizationIsoAffineLimit B S hS s).hom ≫
        limit.π (etaleNeighborhoodAffineDiagram B S hS s) a := by
  simp [strictHenselizationAffineCone, strictHenselizationCone, strictHenselizationIsoLimit,
    Functor.Initial.limitIso]

/-- The morphism from the strict henselization to `S` as the final étale neighbourhood. -/
def strictHenselizationConeToBase : strictHenselization B S hS s ⟶ S :=
  (strictHenselizationCone B S hS s).π.app (geometricPointBaseNeighborhood B S hS s)

/-- The morphisms from the strict henselization to étale neighbourhoods are morphisms over `S`. -/
theorem strictHenselizationCone_π_comp_hom (U : (geometricPointFiber B S hS s).Elements) :
    (strictHenselizationCone B S hS s).π.app U ≫ B.inclusion.map U.1.obj.hom =
      strictHenselizationConeToBase B S hS s :=
  (strictHenselizationCone B S hS s).w
    ((isTerminalGeometricPointBaseNeighborhood B S hS s).from U)

end AlgebraicGeometry
