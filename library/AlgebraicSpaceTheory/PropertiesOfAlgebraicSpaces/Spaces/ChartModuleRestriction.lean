/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The restriction of a module to the scheme of an étale chart

## Main definitions

* `AlgebraicGeometry.Space.openSubHomOfLE`: the inclusion of an open in a larger one, as a morphism
  over `S`.
* `AlgebraicGeometry.Space.openChartFunctor`: the functor from the opens of a chart `U` to the étale
  charts of `F`.
* `AlgebraicGeometry.Space.chartSchemeRestrictionRingHom`: the homomorphism from the structure sheaf
  of the scheme of a chart to that of `F` on its opens.
* `AlgebraicGeometry.Space.restrictToChartScheme`: the restriction of an `𝒪_F`-module to the scheme
  of an étale chart.
* `AlgebraicGeometry.Space.restrictToChartSchemeFunctor`: the functor `restrictToChartScheme`.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

variable {B S hS F} in
/-- The inclusion of an open in a larger one, as a morphism in the big fppf site. -/
noncomputable def openSubSchemeHomOfLE (A : BigFppfOver B S hS)
    {O O' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') :
    (openSub A O).left ⟶ (openSub A O').left :=
  ObjectProperty.homMk (((BigFppfOver.toScheme B S hS).obj A).homOfLE h)

variable {B S hS F} in
/-- The morphism of schemes of `openSubSchemeHomOfLE` is the inclusion. -/
theorem inclusion_map_openSubSchemeHomOfLE (A : BigFppfOver B S hS)
    {O O' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') :
    B.inclusion.map (openSubSchemeHomOfLE A h) =
      ((BigFppfOver.toScheme B S hS).obj A).homOfLE h :=
  rfl

variable {B S hS F} in
/-- The morphism `openSubSchemeHomOfLE` is compatible with the inclusions in the scheme. -/
theorem openSubSchemeHomOfLE_comp_left (A : BigFppfOver B S hS)
    {O O' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') :
    openSubSchemeHomOfLE A h ≫ (openSubHom A O').left = (openSubHom A O).left := by
  apply B.inclusion.map_injective
  rw [B.inclusion.map_comp]
  change B.inclusion.map (openSubSchemeHomOfLE A h) ≫
      (BigFppfOver.toScheme B S hS).map (openSubHom A O') =
      (BigFppfOver.toScheme B S hS).map (openSubHom A O)
  rw [toScheme_map_openSubHom, toScheme_map_openSubHom,
    inclusion_map_openSubSchemeHomOfLE]
  exact Scheme.homOfLE_ι _ h

variable {B S hS F} in
/-- The inclusion of an open in a larger one, as a morphism over `S`. -/
noncomputable def openSubHomOfLE (A : BigFppfOver B S hS)
    {O O' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') :
    openSub A O ⟶ openSub A O' :=
  Over.homMk (openSubSchemeHomOfLE A h) (by
    change openSubSchemeHomOfLE A h ≫ (openSubHom A O').left ≫ A.hom =
      (openSubHom A O).left ≫ A.hom
    rw [← Category.assoc, openSubSchemeHomOfLE_comp_left])

variable {B S hS F} in
/-- The morphism `openSubHomOfLE` is compatible with the inclusions in the scheme. -/
theorem openSubHomOfLE_comp_openSubHom (A : BigFppfOver B S hS)
    {O O' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') :
    openSubHomOfLE A h ≫ openSubHom A O' = openSubHom A O :=
  Over.OverMorphism.ext (openSubSchemeHomOfLE_comp_left A h)

variable {B S hS F} in
/-- The morphism `openSubHomOfLE` of an equality is the identity. -/
theorem openSubHomOfLE_refl (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    openSubHomOfLE A (le_refl O) = 𝟙 (openSub A O) := by
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  exact Scheme.homOfLE_rfl _ O

variable {B S hS F} in
/-- The morphism `openSubHomOfLE` is compatible with composition. -/
theorem openSubHomOfLE_trans (A : BigFppfOver B S hS)
    {O O' O'' : ((BigFppfOver.toScheme B S hS).obj A).Opens} (h : O ≤ O') (h' : O' ≤ O'') :
    openSubHomOfLE A (h.trans h') = openSubHomOfLE A h ≫ openSubHomOfLE A h' := by
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  exact (Scheme.homOfLE_homOfLE _ h h').symm

/-- The morphism of étale charts of an inclusion of opens of a chart. -/
noncomputable def openChartHomOfLE (U : SmallEtale B S hS F)
    {O O' : (chartScheme U).Opens} (h : O ≤ O') :
    openChart B S hS F U O ⟶ openChart B S hS F U O' :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) h)
    (by
      change yoneda.map (openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) h) ≫
          yoneda.map (openSubHom ((SmallEtale.toOver B S hS F).obj U) O') ≫ U.1.hom =
          yoneda.map (openSubHom ((SmallEtale.toOver B S hS F).obj U) O) ≫ U.1.hom
      rw [← Category.assoc, ← yoneda.map_comp,
        openSubHomOfLE_comp_openSubHom ((SmallEtale.toOver B S hS F).obj U) h]))

/-- The functor from the opens of a chart `U` to the étale charts of `F`. -/
noncomputable def openChartFunctor (U : SmallEtale B S hS F) :
    (chartScheme U).Opens ⥤ SmallEtale B S hS F where
  obj O := openChart B S hS F U O
  map {O O'} i := openChartHomOfLE B S hS F U i.le
  map_id O := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) (le_refl O) = 𝟙 _
    exact openSubHomOfLE_refl _ O
  map_comp {O O' O''} i j := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) (i.le.trans j.le) =
      openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) i.le ≫
        openSubHomOfLE ((SmallEtale.toOver B S hS F).obj U) j.le
    exact openSubHomOfLE_trans _ i.le j.le

/-- The homomorphism from the structure sheaf of the scheme of a chart to that of `F` on its opens.
-/
noncomputable def chartSchemeRestrictionRingHom (U : SmallEtale B S hS F) :
    (chartScheme U).ringCatSheaf.obj ⟶
      (openChartFunctor B S hS F U).op ⋙
        (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat) :=
  Functor.whiskerRight (Scheme.restrictFunctorΓ (X := chartScheme U)).inv
    (forget₂ CommRingCat RingCat)

/-- The restriction of an `𝒪_F`-module to the scheme of an étale chart. -/
noncomputable def restrictToChartScheme (hF : IsAlgebraicSpace B S hS F)
    (M : Modules.{u, m} B S hS F hF) (U : SmallEtale B S hS F) :
    SheafOfModules.{max u m} (chartScheme U).ringCatSheaf := by
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme U))
      AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite _ _
  letI : (Opens.grothendieckTopology (chartScheme U)).WEqualsLocallyBijective
      AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  exact (PresheafOfModules.sheafification
      (𝟙 (chartScheme U).ringCatSheaf.obj)).obj
    ((PresheafOfModules.pushforward
        (chartSchemeRestrictionRingHom B S hS F U)).obj
      (SheafOfModules.uliftForPresentation M).val)

/-- The functor `restrictToChartScheme`. -/
noncomputable def restrictToChartSchemeFunctor (hF : IsAlgebraicSpace B S hS F)
    (U : SmallEtale B S hS F) :
    Modules.{u, m} B S hS F hF ⥤ SheafOfModules.{max u m} (chartScheme U).ringCatSheaf := by
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme U))
      AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite _ _
  letI : (Opens.grothendieckTopology (chartScheme U)).WEqualsLocallyBijective
      AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  exact SheafOfModules.uliftForPresentationFunctor.{u + 1, u, u, m, u} ⋙
    SheafOfModules.forget _ ⋙
    PresheafOfModules.pushforward (chartSchemeRestrictionRingHom B S hS F U) ⋙
    PresheafOfModules.sheafification (𝟙 (chartScheme U).ringCatSheaf.obj)

end AlgebraicGeometry.Space

end
