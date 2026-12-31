/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite

/-!
# The sheaf of modules on an étale chart

## Main definitions

* `AlgebraicGeometry.Space.etaleChartScheme`: the scheme of an étale chart of `X`.
* `AlgebraicGeometry.Space.chartOpenOver`: an open of an étale chart, as a scheme over the base.
* `AlgebraicGeometry.Space.chartOpens`: the functor from the opens of a chart `U` to the small étale
  site of `X`.
* `AlgebraicGeometry.Space.chartRestrictionRingHom`: the homomorphism from the structure sheaf of a
  chart to the restriction of the structure sheaf of `X`.
* `AlgebraicGeometry.Space.restrictToChart`: the restriction `𝓕|_U` of an `𝒪_X`-module to an étale
  chart `U`.

## Main results

* `AlgebraicGeometry.Space.chartOpen_isEtaleChart`: an open of an étale chart is an étale chart.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)


/-- The scheme of an étale chart of `X`. -/
abbrev etaleChartScheme (U : SmallEtale B S hS X) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj U.obj.left

/-- An open of an étale chart, as a scheme over the base. -/
noncomputable def chartOpenOver (U : SmallEtale B S hS X)
    (V : (etaleChartScheme B S hS U).Opens) : BigFppfOver B S hS :=
  Over.mk (Y := ⟨V.toScheme,
    lt_of_le_of_lt (Scheme.size_coe_opens_le _ V) U.obj.left.left.property⟩)
    (ObjectProperty.homMk V.ι ≫ U.obj.left.hom)

/-- The inclusion of an open in its chart. -/
noncomputable def chartOpenOverι (U : SmallEtale B S hS X)
    (V : (etaleChartScheme B S hS U).Opens) :
    chartOpenOver B S hS U V ⟶ U.obj.left :=
  Over.homMk (ObjectProperty.homMk V.ι) rfl

/-- The morphism over the base of an inclusion of opens of a chart. -/
noncomputable def chartOpenOverMap (U : SmallEtale B S hS X)
    {V W : (etaleChartScheme B S hS U).Opens} (i : V ⟶ W) :
    chartOpenOver B S hS U V ⟶ chartOpenOver B S hS U W :=
  Over.homMk (ObjectProperty.homMk ((etaleChartScheme B S hS U).homOfLE i.le)) (by
    apply ObjectProperty.hom_ext
    change (etaleChartScheme B S hS U).homOfLE i.le ≫ W.ι ≫ _ = _
    rw [← Category.assoc, Scheme.homOfLE_ι]
    rfl)

/-- The morphism `chartOpenOverMap` is compatible with the inclusions in the chart. -/
theorem chartOpenOverMap_comp_ι (U : SmallEtale B S hS X)
    {V W : (etaleChartScheme B S hS U).Opens} (i : V ⟶ W) :
    chartOpenOverMap B S hS U i ≫ chartOpenOverι B S hS U W =
      chartOpenOverι B S hS U V :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Scheme.homOfLE_ι _ i.le))

/-- The morphism `chartOpenOverMap` of an identity is an identity. -/
theorem chartOpenOverMap_id (U : SmallEtale B S hS X)
    (V : (etaleChartScheme B S hS U).Opens) :
    chartOpenOverMap B S hS U (𝟙 V) = 𝟙 (chartOpenOver B S hS U V) :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Scheme.homOfLE_rfl _ _))

/-- The morphism `chartOpenOverMap` of a composition is the composition. -/
theorem chartOpenOverMap_comp (U : SmallEtale B S hS X)
    {V W T : (etaleChartScheme B S hS U).Opens} (i : V ⟶ W) (j : W ⟶ T) :
    chartOpenOverMap B S hS U (i ≫ j) =
      chartOpenOverMap B S hS U i ≫ chartOpenOverMap B S hS U j :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Scheme.homOfLE_homOfLE _ i.le j.le).symm)

/-- An open of an étale chart is an étale chart. -/
theorem chartOpen_isEtaleChart (U : SmallEtale B S hS X)
    (V : (etaleChartScheme B S hS U).Opens) :
    IsEtaleChart B S hS X
      (CostructuredArrow.mk (yoneda.map (chartOpenOverι B S hS U V) ≫ U.obj.hom)) := by
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have : MorphismProperty.IsStableUnderComposition
      (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@Etale.{u} : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  have : P.IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.inverseImage _
  have : P.IsStableUnderBaseChange := ⟨fun sq hg ↦
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Etale.{u}) (sq.map (BigFppfOver.toScheme B S hS)) hg⟩
  have : P.presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition P
  apply MorphismProperty.IsStableUnderComposition.comp_mem (P := P.presheaf)
    _ _ _ U.property
  apply (P.relative_map_iff (F := yoneda)).2
  change Etale V.ι
  infer_instance

/-- The functor from the opens of a chart `U` to the small étale site of `X`. -/
noncomputable def chartOpens (U : SmallEtale B S hS X) :
    (etaleChartScheme B S hS U).Opens ⥤ SmallEtale B S hS X where
  obj V := ⟨CostructuredArrow.mk (yoneda.map (chartOpenOverι B S hS U V) ≫ U.obj.hom),
    chartOpen_isEtaleChart B S hS U V⟩
  map {V W} i := ObjectProperty.homMk (CostructuredArrow.homMk
    (chartOpenOverMap B S hS U i) (by
      change yoneda.map (chartOpenOverMap B S hS U i) ≫
          yoneda.map (chartOpenOverι B S hS U W) ≫ U.obj.hom =
        yoneda.map (chartOpenOverι B S hS U V) ≫ U.obj.hom
      rw [← Category.assoc, ← Functor.map_comp, chartOpenOverMap_comp_ι]))
  map_id V := ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ (chartOpenOverMap_id B S hS U V))
  map_comp i j := ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ (chartOpenOverMap_comp B S hS U i j))

/-- The restriction of the structure sheaf of `X` to the opens of a chart is the presheaf of regular
functions. -/
theorem chartOpens_op_comp_ringSheaf (U : SmallEtale B S hS X) :
    (chartOpens B S hS U).op ⋙
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj =
      ((etaleChartScheme B S hS U).restrictFunctor.op ⋙
          (Over.forget (etaleChartScheme B S hS U)).op ⋙ Scheme.Γ) ⋙
        forget₂ CommRingCat RingCat :=
  rfl

/-- The homomorphism from the structure sheaf of a chart to the restriction of the structure sheaf
of `X`. -/
noncomputable def chartRestrictionRingHom (U : SmallEtale B S hS X) :
    (etaleChartScheme B S hS U).ringCatSheaf.obj ⟶
      (chartOpens B S hS U).op ⋙
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj :=
  Functor.whiskerRight (Scheme.restrictFunctorΓ (X := etaleChartScheme B S hS U)).inv
      (forget₂ CommRingCat RingCat) ≫
    eqToHom (chartOpens_op_comp_ringSheaf B S hS hX U).symm

/-- The restriction of an `𝒪_X`-module to the opens of a chart, as a presheaf of modules. -/
noncomputable def chartRestrictionPresheaf (G : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    PresheafOfModules.{max u m} (etaleChartScheme B S hS U).ringCatSheaf.obj :=
  letI catSpaceModules : Category (PresheafOfModules.{max u m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj) :=
    inferInstance
  letI catChartModules : Category (PresheafOfModules.{max u m}
      (etaleChartScheme B S hS U).ringCatSheaf.obj) := inferInstance
  @Functor.obj _ catSpaceModules _ catChartModules
    (PresheafOfModules.pushforward.{max u m} (chartRestrictionRingHom B S hS hX U))
    (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u} G).val

/-- The restriction `𝓕|_U` of an `𝒪_X`-module to an étale chart `U`. -/
noncomputable def restrictToChart (G : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    SheafOfModules.{max u m} (etaleChartScheme B S hS U).ringCatSheaf := by
  let J := Opens.grothendieckTopology (etaleChartScheme B S hS U)
  letI : HasSheafify J AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m} _
  exact (PresheafOfModules.sheafification.{max u m}
    (𝟙 (etaleChartScheme B S hS U).ringCatSheaf.obj)).obj
    (chartRestrictionPresheaf B S hS hX G U)

end AlgebraicGeometry.Space

end
