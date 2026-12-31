/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureMapSharp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleDirectImage

/-!
# The structure map of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`.  This file constructs the homomorphism
`f♯ : 𝒪_Y ⟶ f_*𝒪_X` of sheaves of rings on the small étale site of `Y`, and with it the direct image
of modules.

The sections of `f_*𝒪_X` over an étale chart `V` of `Y` are the limit of the sections of `𝒪_X` over
the étale charts of `X` over `X ×_Y V`.  The map `f♯` sends a function on `V` to its pullbacks to
these charts.

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackRingSheafMapOfNatTrans`: the morphism of sheaves of rings
  induced by a natural transformation of functors between sheaves of sets.
* `AlgebraicGeometry.Space.structureRingSheaf`, `AlgebraicGeometry.Space.structureSetSheaf`: the
  structure sheaf as a sheaf of rings and as a sheaf of sets.
* `AlgebraicGeometry.Space.ranProj`: the projections of the right Kan extension along the comparison
  functor.
* `AlgebraicGeometry.Space.chartBaseChangeMap`, `AlgebraicGeometry.Space.chartPullback`: the
  morphism from a chart over `X ×_Y V` to `V`, and pullback of functions along it.
* `AlgebraicGeometry.Space.structureMapApp`, `AlgebraicGeometry.Space.structureSharp`: the structure
  map on sections and as a morphism of sheaves.
* `AlgebraicGeometry.Space.modulePushforward`: the direct image of modules.

## Main results

* `AlgebraicGeometry.Space.smallEtaleComparisonRanIso`: the inverse of the comparison equivalence is
  the right Kan extension along the comparison functor.
* `AlgebraicGeometry.Space.chartProjection_structureMapApp`: the projection of the structure map to
  a chart is pullback of functions.
* `AlgebraicGeometry.Space.chartProjection_ext`: a section of the direct image is determined by its
  projections to the charts.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  {Φ Φ' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']
  (O : Sheaf K RingCat.{ww'})

/-- The morphism between the images of a sheaf of rings `O` under two functors which preserve finite
products, induced by a natural transformation of the functors. -/
noncomputable def pullbackRingSheafMapOfNatTrans (θ : Φ ⟶ Φ') :
    pullbackRingSheaf J Φ O ⟶ pullbackRingSheaf J Φ' O where
  hom :=
    { app := fun Z ↦
        letI := ringObjRing O (Φ ⋙ sectionsFunctor J Z)
        letI := ringObjRing O (Φ' ⋙ sectionsFunctor J Z)
        RingCat.ofHom (ringObjHom O (Functor.whiskerRight θ (sectionsFunctor J Z)))
      naturality := fun Z₁ Z₂ g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact NatTrans.naturality_apply (θ.app (ringSheaf O)).hom g x }

/-- The morphism `pullbackRingSheafMapOfNatTrans` is the natural transformation on sheaves of sets.
-/
@[simp]
lemma ringSheafMap_pullbackRingSheafMapOfNatTrans (θ : Φ ⟶ Φ') :
    (sheafCompose J (forget RingCat.{ww})).map (pullbackRingSheafMapOfNatTrans J O θ) =
      θ.app (ringSheaf O) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The right Kan extension along the comparison functor -/

/-- Presheaves of sets have pointwise right Kan extensions along the comparison functor. -/
instance hasPointwiseRightKanExtension_comparisonFunctor (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) :
    (comparisonFunctor B S hS X).op.HasPointwiseRightKanExtension F :=
  fun _ ↦ inferInstance

/-- The right Kan extension of sheaves of sets along the comparison functor. -/
noncomputable abbrev smallEtaleComparisonRan (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) ⥤
      Sheaf (SpacesEtale.topology B S hS X) (Type u) :=
  (comparisonFunctor B S hS X).sheafPushforwardCocontinuous (Type u)
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)

/-- The inverse of the comparison equivalence is the right Kan extension along the comparison
functor. -/
noncomputable def smallEtaleComparisonRanIso (X : AlgebraicSpaces B S hS) :
    (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse ≅
      smallEtaleComparisonRan B S hS X :=
  Adjunction.rightAdjointUniq (smallEtaleComparisonRestriction B S hS X).asEquivalence.toAdjunction
    ((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))

/-- The direct image of sheaves of sets, with the inverse of the comparison equivalence replaced by
the right Kan extension. -/
noncomputable def smallEtaleDirectImageRan (f : X ⟶ Y) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS Y.1) (Type u) :=
  smallEtaleComparisonRan B S hS X ⋙
    (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
    smallEtaleComparisonRestriction B S hS Y

/-- The functor `smallEtaleDirectImageRan` is isomorphic to the direct image. -/
noncomputable def smallEtaleDirectImageRanIso (f : X ⟶ Y) :
    smallEtaleDirectImage B S hS f ≅ smallEtaleDirectImageRan B S hS f :=
  Functor.isoWhiskerRight (smallEtaleComparisonRanIso B S hS X) _

/-- The functor `smallEtaleDirectImageRan` preserves finite products. -/
instance smallEtaleDirectImageRan_preservesFiniteProducts (f : X ⟶ Y) :
    PreservesFiniteProducts (smallEtaleDirectImageRan B S hS f) :=
  ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (smallEtaleDirectImageRanIso B S hS f)⟩

/-! ### Pullback of functions to charts -/

/-- The algebraic space `X ×_Y V`, étale over `X`, for an étale chart `V` of `Y`. -/
noncomputable abbrev chartBaseChange (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    SpacesEtale B S hS X :=
  (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj V)

/-- The morphism to `V` from an étale chart of `X` over `X ×_Y V`. -/
noncomputable def chartBaseChangeMap (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (SmallEtale.toOver B S hS X.1).obj j.right.unop ⟶ (SmallEtale.toOver B S hS Y.1).obj V :=
  yoneda.preimage
    (((SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
      (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V)).hom)

/-- The morphism `chartBaseChangeMap` represents the composite of the chart with the projection to
`V`. -/
theorem yoneda_map_chartBaseChangeMap (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    yoneda.map (chartBaseChangeMap B S hS f V j) =
      ((SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V)).hom :=
  yoneda.map_preimage _

/-- The comparison functor sends a morphism of étale charts to the morphism of the represented
presheaves. -/
theorem toSpaces_comparisonFunctor_map_hom (X : AlgebraicSpaces B S hS)
    {U V : SmallEtale B S hS X.1} (k : U ⟶ V) :
    ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map k)).hom =
      yoneda.map ((SmallEtale.toOver B S hS X.1).map k) :=
  eq_of_heq (comparisonFunctor_map B S hS X k)

/-- The morphisms `chartBaseChangeMap` are compatible with morphisms of étale charts of `X` over `X
×_Y V`. -/
theorem chartBaseChangeMap_comp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j₁ j₂ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂) :
    chartBaseChangeMap B S hS f V j₂ =
      (SmallEtale.toOver B S hS X.1).map φ.right.unop ≫ chartBaseChangeMap B S hS f V j₁ := by
  apply yoneda.map_injective
  have hw : j₂.hom.unop =
      (comparisonFunctor B S hS X).map φ.right.unop ≫ j₁.hom.unop :=
    congrArg Quiver.Hom.unop (StructuredArrow.w φ).symm
  rw [Functor.map_comp, yoneda_map_chartBaseChangeMap, yoneda_map_chartBaseChangeMap, hw,
    Functor.map_comp, Category.assoc,
    ← toSpaces_comparisonFunctor_map_hom B S hS X φ.right.unop]
  exact ObjectProperty.FullSubcategory.comp_hom _
    ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map φ.right.unop)) _

/-- The morphisms `chartBaseChangeMap` are compatible with morphisms of étale charts of `Y`. -/
theorem chartBaseChangeMap_map (f : X ⟶ Y) {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (chartBaseChange B S hS f V₁)) (comparisonFunctor B S hS X).op) :
    chartBaseChangeMap B S hS f V₂
        (StructuredArrow.mk
          (((spacesBaseChange B S hS f).functor.map
            ((comparisonFunctor B S hS Y).map m)).op ≫ j.hom)) =
      chartBaseChangeMap B S hS f V₁ j ≫ (SmallEtale.toOver B S hS Y.1).map m := by
  apply yoneda.map_injective
  rw [Functor.map_comp, yoneda_map_chartBaseChangeMap, yoneda_map_chartBaseChangeMap,
    ← toSpaces_comparisonFunctor_map_hom B S hS Y m]
  have hn : (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map m)) ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V₂) =
      (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V₁) ≫
        (SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map m) :=
    (spacesBaseChange B S hS f).projection.naturality _
  change (((SpacesEtale.toSpaces B S hS X).map
      (j.hom.unop ≫ (spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map m)) ≫ _)).hom = _
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
  exact ObjectProperty.FullSubcategory.comp_hom _ _
    ((SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map m))

/-! ### The structure map on sections -/

/-- The structure sheaf of an algebraic space as a sheaf of rings on the small étale site. -/
noncomputable abbrev structureRingSheaf (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) RingCat.{u} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)

/-- The structure sheaf of an algebraic space as a sheaf of sets. -/
noncomputable abbrev structureSetSheaf (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) :=
  (sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).obj
    (structureRingSheaf B S hS X)

/-- Pullback of functions from an étale chart `V` of `Y` to an étale chart of `X` over `X ×_Y V`. -/
noncomputable def chartPullback (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (structureSetSheaf B S hS Y).obj.obj (op V) ⟶
      (structureSetSheaf B S hS X).obj.obj j.right :=
  (forget CommRingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f V j)).op)

/-- Pullback of functions along a composite `b ≫ c` is pullback along `c` followed by pullback along
`b`. -/
private theorem forget_map_Gamma_toScheme_op_of_eq_comp {P Q R : BigFppfOver B S hS}
    {a : P ⟶ R} {b : P ⟶ Q} {c : Q ⟶ R} (h : a = b ≫ c) :
    (forget CommRingCat.{u}).map (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map a).op) =
      (forget CommRingCat.{u}).map (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map c).op) ≫
        (forget CommRingCat.{u}).map (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map b).op) := by
  rw [h, Functor.map_comp, op_comp, Functor.map_comp, Functor.map_comp]

/-- Pullback of functions is compatible with morphisms of étale charts of `X` over `X ×_Y V`. -/
theorem chartPullback_comp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j₁ j₂ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂) :
    chartPullback B S hS f V j₂ =
      chartPullback B S hS f V j₁ ≫
        (structureSetSheaf B S hS X).obj.map φ.right := by
  exact forget_map_Gamma_toScheme_op_of_eq_comp B S hS (chartBaseChangeMap_comp B S hS f V φ)

/-- The cone given by the pullbacks of functions from `V` to the étale charts of `X` over `X ×_Y V`.
-/
noncomputable def chartPullbackCone (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    Cone (StructuredArrow.proj (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op ⋙ (structureSetSheaf B S hS X).obj) where
  pt := (structureSetSheaf B S hS Y).obj.obj (op V)
  π :=
    { app := fun j ↦ chartPullback B S hS f V j
      naturality := fun _ _ φ ↦
        (Category.id_comp _).trans (chartPullback_comp B S hS f V φ) }

/-- Restriction to charts is left adjoint to the right Kan extension along the comparison
functor. -/
noncomputable abbrev comparisonAdjunction (X : AlgebraicSpaces B S hS) :
    smallEtaleComparisonRestriction B S hS X ⊣ smallEtaleComparisonRan B S hS X :=
  (comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)

/-- The projection from the sections of the right Kan extension over `A` to the sections over an
étale chart over `A`, natural in the sheaf. -/
noncomputable def ranProj (X : AlgebraicSpaces B S hS) (A : SpacesEtale B S hS X)
    (j : StructuredArrow (op A) (comparisonFunctor B S hS X).op) :
    smallEtaleComparisonRan B S hS X ⋙
        sectionsFunctor (SpacesEtale.topology B S hS X) (op A) ⟶
      sectionsFunctor (SmallEtale.topology B S hS X.1) j.right :=
  Functor.whiskerLeft (smallEtaleComparisonRan B S hS X) (sectionsRestrict j.hom) ≫
    Functor.whiskerRight (comparisonAdjunction B S hS X).counit
      (sectionsFunctor (SmallEtale.topology B S hS X.1) j.right)

/-- The sections of the right Kan extension of `F` over `A` are the limit of the sections of `F`
over the étale charts over `A`. -/
noncomputable def ranIsLimit (X : AlgebraicSpaces B S hS) (A : SpacesEtale B S hS X)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    IsLimit ((Functor.RightExtension.mk _
      ((comparisonFunctor B S hS X).op.ranCounit.app F.obj)).coneAt (op A)) :=
  (comparisonFunctor B S hS X).op.isPointwiseRightKanExtensionRanCounit F.obj (op A)

/-- The map `ranProj` is the projection of the limit cone. -/
theorem ranProj_app_apply (X : AlgebraicSpaces B S hS) (A : SpacesEtale B S hS X)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (j : StructuredArrow (op A) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj F.obj).obj (op A)) :
    (ranProj B S hS X A j).app F a =
      ((Functor.RightExtension.mk _
        ((comparisonFunctor B S hS X).op.ranCounit.app F.obj)).coneAt (op A)).π.app j a := by
  have h : ((comparisonAdjunction B S hS X).counit.app F).hom =
      (comparisonFunctor B S hS X).op.ranCounit.app F.obj := by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  exact congrArg (fun k ↦ k.app j.right
    (((comparisonFunctor B S hS X).op.ran.obj F.obj).map j.hom a)) h

/-- Two sections of the right Kan extension are equal if all their projections are equal. -/
theorem ranProj_ext (X : AlgebraicSpaces B S hS) (A : SpacesEtale B S hS X)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {a b : ((comparisonFunctor B S hS X).op.ran.obj F.obj).obj (op A)}
    (h : ∀ j, (ranProj B S hS X A j).app F a = (ranProj B S hS X A j).app F b) :
    a = b :=
  (Types.isLimitEquivSections (ranIsLimit B S hS X A F)).injective
    (Subtype.ext (funext fun j ↦ (ranProj_app_apply B S hS X A F j a).symm.trans
      ((h j).trans (ranProj_app_apply B S hS X A F j b))))

/-- The projection of a restriction is the projection along the composite. -/
theorem ranProj_map (X : AlgebraicSpaces B S hS) {A A' : SpacesEtale B S hS X} (n : A ⟶ A')
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (j : StructuredArrow (op A) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj F.obj).obj (op A')) :
    (ranProj B S hS X A j).app F
        (((comparisonFunctor B S hS X).op.ran.obj F.obj).map n.op a) =
      (ranProj B S hS X A' (StructuredArrow.mk (n.op ≫ j.hom))).app F a :=
  (ranProj_app_apply B S hS X A F j _).trans
    ((congrArg (fun y ↦ ((comparisonFunctor B S hS X).op.ranCounit.app F.obj).app j.right y)
      (Functor.map_comp_apply ((comparisonFunctor B S hS X).op.ran.obj F.obj)
        n.op j.hom a).symm).trans
      (ranProj_app_apply B S hS X A' F (StructuredArrow.mk (n.op ≫ j.hom)) a).symm)

/-- The sections of the direct image of `𝒪_X` over an étale chart `V` of `Y` are the limit of the
sections of `𝒪_X` over the étale charts of `X` over `X ×_Y V`. -/
noncomputable def chartIsLimit (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    IsLimit ((Functor.RightExtension.mk _
      ((comparisonFunctor B S hS X).op.ranCounit.app
        (structureSetSheaf B S hS X).obj)).coneAt
      (op (chartBaseChange B S hS f V))) :=
  ranIsLimit B S hS X (chartBaseChange B S hS f V) (structureSetSheaf B S hS X)

/-- The structure map on sections over an étale chart `V` of `Y`: it sends a function to the family
of its pullbacks. -/
noncomputable def structureMapApp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    (structureSetSheaf B S hS Y).obj.obj (op V) ⟶
      ((comparisonFunctor B S hS X).op.ran.obj
        (structureSetSheaf B S hS X).obj).obj
        (op (chartBaseChange B S hS f V)) :=
  (chartIsLimit B S hS f V).lift (chartPullbackCone B S hS f V)

/-- The projection from the sections of the direct image over `V` to the sections over an étale
chart of `X` over `X ×_Y V`, natural in the sheaf. -/
noncomputable def chartProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    smallEtaleDirectImageRan B S hS f ⋙
        sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V) ⟶
      sectionsFunctor (SmallEtale.topology B S hS X.1) j.right :=
  ranProj B S hS X (chartBaseChange B S hS f V) j

/-- On the structure sheaf, the map `chartProjection` is the projection of the limit cone. -/
theorem chartProjection_app_apply (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).obj
      (op (chartBaseChange B S hS f V))) :
    (chartProjection B S hS f V j).app (structureSetSheaf B S hS X) a =
      ((Functor.RightExtension.mk _
        ((comparisonFunctor B S hS X).op.ranCounit.app
          (structureSetSheaf B S hS X).obj)).coneAt
        (op (chartBaseChange B S hS f V))).π.app j a :=
  ranProj_app_apply B S hS X _ _ j a

/-- The projection of the structure map to a chart is pullback of functions. -/
theorem chartProjection_structureMapApp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (g : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    (chartProjection B S hS f V j).app (structureSetSheaf B S hS X)
        (structureMapApp B S hS f V g) =
      chartPullback B S hS f V j g := by
  rw [chartProjection_app_apply]
  exact congrArg (fun φ ↦ φ g)
    ((chartIsLimit B S hS f V).fac (chartPullbackCone B S hS f V) j)

/-- Pullback of functions to a chart, as a ring homomorphism. -/
noncomputable def chartPullbackRingHom (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (structureRingSheaf B S hS Y).obj.obj (op V) →+*
      (structureRingSheaf B S hS X).obj.obj j.right :=
  (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f V j)).op).hom

/-- The sections of the direct image over `V`, as a functor of the sheaf. -/
noncomputable abbrev directImageSections (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) ⥤ Type u :=
  smallEtaleDirectImageRan B S hS f ⋙
    sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)

/-- Two sections of the direct image of `𝒪_X` over `V` are equal if all their projections are equal.
-/
theorem chartProjection_ext (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {a b : ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).obj
      (op (chartBaseChange B S hS f V))}
    (h : ∀ j, (chartProjection B S hS f V j).app (structureSetSheaf B S hS X) a =
      (chartProjection B S hS f V j).app (structureSetSheaf B S hS X) b) :
    a = b :=
  ranProj_ext B S hS X _ _ h

/-- The structure map on sections preserves addition. -/
theorem structureMapApp_add (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (x y : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    structureMapApp B S hS f V (x + y) =
      ringAddObj (structureRingSheaf B S hS X) (directImageSections B S hS f V)
        (structureMapApp B S hS f V x) (structureMapApp B S hS f V y) := by
  refine chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (chartProjection_structureMapApp B S hS f V j (x + y)).trans ?_
  refine ((chartPullbackRingHom B S hS f V j).map_add x y).trans ?_
  refine (congrArg₂ (· + ·) (chartProjection_structureMapApp B S hS f V j x).symm
    (chartProjection_structureMapApp B S hS f V j y).symm).trans ?_
  exact (sectionsFunctor_map_ringAddHom (structureRingSheaf B S hS X) j.right _ _).symm.trans
    (ringAddObj_naturality (structureRingSheaf B S hS X)
      (chartProjection B S hS f V j) _ _).symm

/-- The structure map on sections preserves multiplication. -/
theorem structureMapApp_mul (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (x y : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    structureMapApp B S hS f V (x * y) =
      ringMulObj (structureRingSheaf B S hS X) (directImageSections B S hS f V)
        (structureMapApp B S hS f V x) (structureMapApp B S hS f V y) := by
  refine chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (chartProjection_structureMapApp B S hS f V j (x * y)).trans ?_
  refine ((chartPullbackRingHom B S hS f V j).map_mul x y).trans ?_
  refine (congrArg₂ (· * ·) (chartProjection_structureMapApp B S hS f V j x).symm
    (chartProjection_structureMapApp B S hS f V j y).symm).trans ?_
  exact (sectionsFunctor_map_ringMulHom (structureRingSheaf B S hS X) j.right _ _).symm.trans
    (ringMulObj_naturality (structureRingSheaf B S hS X)
      (chartProjection B S hS f V j) _ _).symm

/-- The structure map on sections preserves zero. -/
theorem structureMapApp_zero (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    structureMapApp B S hS f V (0 : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) =
      ringZeroObj (structureRingSheaf B S hS X) (directImageSections B S hS f V) := by
  refine chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (chartProjection_structureMapApp B S hS f V j 0).trans ?_
  refine (chartPullbackRingHom B S hS f V j).map_zero.trans ?_
  exact (sectionsFunctor_map_ringZeroHom (structureRingSheaf B S hS X) j.right _).symm.trans
    (ringZeroObj_naturality (structureRingSheaf B S hS X)
      (chartProjection B S hS f V j)).symm

/-- The structure map on sections preserves one. -/
theorem structureMapApp_one (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    structureMapApp B S hS f V (1 : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) =
      ringOneObj (structureRingSheaf B S hS X) (directImageSections B S hS f V) := by
  refine chartProjection_ext B S hS f V (fun j ↦ ?_)
  refine (chartProjection_structureMapApp B S hS f V j 1).trans ?_
  refine (chartPullbackRingHom B S hS f V j).map_one.trans ?_
  exact (sectionsFunctor_map_ringOneHom (structureRingSheaf B S hS X) j.right _).symm.trans
    (ringOneObj_naturality (structureRingSheaf B S hS X)
      (chartProjection B S hS f V j)).symm

/-- The projection of a restriction is the projection to the chart over the larger base change. -/
theorem chartProjection_map (f : X ⟶ Y) {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (chartBaseChange B S hS f V₁)) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).obj
      (op (chartBaseChange B S hS f V₂))) :
    (chartProjection B S hS f V₁ j).app (structureSetSheaf B S hS X)
        (((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).map
          ((spacesBaseChange B S hS f).functor.map
            ((comparisonFunctor B S hS Y).map m)).op a) =
      (chartProjection B S hS f V₂ (StructuredArrow.mk
        (((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map m)).op ≫ j.hom))).app
        (structureSetSheaf B S hS X) a :=
  ranProj_map B S hS X _ _ j a

/-- Pullback of functions is compatible with restriction along morphisms of étale charts of `Y`. -/
theorem chartPullback_map (f : X ⟶ Y) {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₁ ⟶ V₂)
    (j : StructuredArrow (op (chartBaseChange B S hS f V₁)) (comparisonFunctor B S hS X).op)
    (x : ToType ((structureRingSheaf B S hS Y).obj.obj (op V₂))) :
    chartPullback B S hS f V₂ (StructuredArrow.mk
        (((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map m)).op ≫ j.hom)) x =
      chartPullback B S hS f V₁ j ((structureSetSheaf B S hS Y).obj.map m.op x) := by
  exact congrArg (fun φ ↦ φ x)
    (forget_map_Gamma_toScheme_op_of_eq_comp B S hS (chartBaseChangeMap_map B S hS f m j))

/-- The structure map on sections commutes with restriction. -/
theorem structureMapApp_naturality (f : X ⟶ Y) {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₁ ⟶ V₂)
    (x : ToType ((structureRingSheaf B S hS Y).obj.obj (op V₂))) :
    structureMapApp B S hS f V₁ ((structureSetSheaf B S hS Y).obj.map m.op x) =
      ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).map
        ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map m)).op
        (structureMapApp B S hS f V₂ x) := by
  refine chartProjection_ext B S hS f V₁ (fun j ↦ ?_)
  refine (chartProjection_structureMapApp B S hS f V₁ j _).trans (Eq.symm ?_)
  refine (chartProjection_map B S hS f m j _).trans ?_
  exact (chartProjection_structureMapApp B S hS f V₂ _ x).trans
    (chartPullback_map B S hS f m j x)

/-! ### The structure map and the direct image of modules -/

/-- The structure map `f♯ : 𝒪_Y ⟶ f_*𝒪_X` with values in the right Kan extension form of the direct
image. -/
noncomputable def structureSharpRan (f : X ⟶ Y) :
    structureRingSheaf B S hS Y ⟶
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
        (smallEtaleDirectImageRan B S hS f) (structureRingSheaf B S hS X) where
  hom :=
    { app := fun Z ↦
        letI := ringObjRing (structureRingSheaf B S hS X)
          (smallEtaleDirectImageRan B S hS f ⋙
            sectionsFunctor (SmallEtale.topology B S hS Y.1) Z)
        RingCat.ofHom
        { toFun := structureMapApp B S hS f Z.unop
          map_add' := structureMapApp_add B S hS f Z.unop
          map_mul' := structureMapApp_mul B S hS f Z.unop
          map_zero' := structureMapApp_zero B S hS f Z.unop
          map_one' := structureMapApp_one B S hS f Z.unop }
      naturality := fun _ _ g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact structureMapApp_naturality B S hS f g.unop x }

/-- The structure map `f♯ : 𝒪_Y ⟶ f_*𝒪_X` of a morphism of algebraic spaces. -/
noncomputable def structureSharp (f : X ⟶ Y) :
    structureRingSheaf B S hS Y ⟶ structureRingSheafDirectImage B S hS f :=
  structureSharpRan B S hS f ≫
    pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv

/-- The direct image of `𝒪_X`-modules along a morphism `f : X ⟶ Y` of algebraic spaces, as
`𝒪_Y`-modules through the structure map. -/
@[stacks 03LU "pushforward"]
noncomputable def modulePushforward (f : X ⟶ Y) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2 :=
  modulePushforwardOfStructureMap B S hS f (structureSharp B S hS f)

end AlgebraicGeometry.Space

end
