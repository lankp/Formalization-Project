/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProductModuleLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomTransport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartModuleLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProductChartSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts

/-!
# Morphisms of modules along a limit of base changes of an algebraic space

Let `X₀` be an algebraic space over `S` and `T : I ⥤ (Sch/S)` a cofiltered system of affine
schemes whose underlying schemes have a limit `c`. For quasi-coherent modules `𝒢`, `ℋ` of finite
presentation on a quasi-compact base change `Y₀ = h_{T i₀} ⨯ X₀`, two morphisms `𝒢 ⟶ ℋ` whose
inverse images to `h_{c.pt} ⨯ X₀` agree have equal inverse images to some `h_{T j} ⨯ X₀`; if
`Y₀` is moreover quasi-separated, a morphism between the inverse images to `h_{c.pt} ⨯ X₀` is,
at some stage `j`, the inverse image of a morphism between the inverse images to
`h_{T j} ⨯ X₀`. These are the morphism clauses of Stacks 07V7 for the limit situation
`h_{T j} ⨯ X₀`.

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open QuasiCoherentDescent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X₀ : AlgebraicSpaces B S hS)
  {I : Type u} [Category.{u} I] (T : I ⥤ BigFppfOver B S hS) (i₀ : I)
  {U₀ : BigFppfOver B S hS} (a₀ : yoneda.obj U₀ ⟶ (productSpace X₀ (T.obj i₀)).1)

/-! ### The charts as morphisms of algebraic spaces -/

/-- The chart `U₀ ×_{T i₀} T j ⟶ h_{T j} ⨯ X₀`, as a morphism of algebraic spaces. -/
noncomputable def productChartSpaceMap (k : Over i₀) :
    schemeSpace ((productChartSystem X₀ T i₀ a₀).obj k) ⟶ productSpace X₀ (T.obj k.left) :=
  ObjectProperty.homMk (productChartMap X₀ a₀ (T.map k.hom))

/-- The chart `U₀ ×_{T i₀} T j ⟶ h_{T j} ⨯ X₀` is étale. -/
theorem isEtale_productChartSpaceMap
    (ha₀ : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀) (k : Over i₀) :
    IsEtale B S hS (productChartSpaceMap X₀ T i₀ a₀ k).hom :=
  (isEtale_iff_presheaf_of_yoneda B S hS _).2 (productChartMap_etale X₀ ha₀ (T.map k.hom))

/-- The chart `U₀ ×_{T i₀} T j ⟶ h_{T j} ⨯ X₀` is an étale covering. -/
theorem isEtaleCovering_productChartSpaceMap
    (ha₀ : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀)
    (hs₀ : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀) (k : Over i₀) :
    IsEtaleCovering B S hS (fun _ : Unit => (schemeSpace ((productChartSystem X₀ T i₀ a₀).obj k)).1)
      (fun _ => (productChartSpaceMap X₀ T i₀ a₀ k).hom) :=
  isEtaleCovering_atlas B S hS (productSpace X₀ (T.obj k.left)).2
    (productChartMap_surjective X₀ hs₀ (T.map k.hom)) (productChartMap_etale X₀ ha₀ (T.map k.hom))

variable (c : Cone T)

/-- The projection of the base change to the cone point to the base change to a stage. -/
noncomputable abbrev productSpaceConeMap (k : I) :
    productSpace X₀ c.pt ⟶ productSpace X₀ (T.obj k) :=
  productSpaceMap X₀ (V := c.pt) (c.π.app k)

/-- The projection of the chart of the cone point to the chart of a stage. -/
noncomputable abbrev productChartConeπ (k : Over i₀) :
    schemeSpace (productChartCone X₀ T i₀ a₀ c).pt ⟶
      schemeSpace ((productChartSystem X₀ T i₀ a₀).obj k) :=
  schemeSpaceMap (U := (productChartCone X₀ T i₀ a₀ c).pt) ((productChartCone X₀ T i₀ a₀ c).π.app k)

/-- The chart `U₀ ×_{T i₀} c.pt ⟶ h_{c.pt} ⨯ X₀`, as a morphism of algebraic spaces. -/
noncomputable def productChartConeSpaceMap :
    schemeSpace (productChartCone X₀ T i₀ a₀ c).pt ⟶ productSpace X₀ c.pt :=
  ObjectProperty.homMk (productChartMap X₀ a₀ (V := c.pt) (c.π.app i₀))

/-- The chart `U₀ ×_{T i₀} c.pt ⟶ h_{c.pt} ⨯ X₀` is an étale covering. -/
theorem isEtaleCovering_productChartConeSpaceMap
    (ha₀ : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀)
    (hs₀ : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀) :
    IsEtaleCovering B S hS (fun _ : Unit => (schemeSpace (productChartCone X₀ T i₀ a₀ c).pt).1)
      (fun _ => (productChartConeSpaceMap X₀ T i₀ a₀ c).hom) :=
  isEtaleCovering_atlas B S hS (productSpace X₀ c.pt).2
    (productChartMap_surjective X₀ hs₀ (V := c.pt) (c.π.app i₀))
    (productChartMap_etale X₀ ha₀ (V := c.pt) (c.π.app i₀))

/-- The chart of the limit lies over the chart of a stage. -/
theorem productChartConeSpaceMap_comp_productSpaceMap (k : Over i₀) :
    productChartConeSpaceMap X₀ T i₀ a₀ c ≫
        productSpaceConeMap X₀ T c k.left =
      productChartConeπ X₀ T i₀ a₀ c k ≫
        productChartSpaceMap X₀ T i₀ a₀ k :=
  ObjectProperty.hom_ext _ (productChartMap_comp_productSpaceMap X₀ a₀ (T.map k.hom)
    (c.π.app i₀) (c.π.app k.left) (c.w k.hom))

/-! ### Morphisms of charts -/

section PairMap

variable {R₀ : BigFppfOver B S hS} (g : R₀ ⟶ U₀)
  (a₁ : yoneda.obj R₀ ⟶ (productSpace X₀ (T.obj i₀)).1) (hg : yoneda.map g ≫ a₀ = a₁)

/-- The morphism of charts `R₀ ×_{T i₀} T j ⟶ U₀ ×_{T i₀} T j` induced by `g : R₀ ⟶ U₀`. -/
noncomputable def productChartSpacePairMap (k : Over i₀) :
    schemeSpace ((productChartSystem X₀ T i₀ a₁).obj k) ⟶
      schemeSpace ((productChartSystem X₀ T i₀ a₀).obj k) :=
  schemeSpaceMap (productChartPairMap X₀ a₀ g a₁ hg (T.map k.hom))

/-- The morphisms of charts induced by `g` commute with the transition maps of the charts. -/
theorem productChartSystem_map_comp_productChartPairMap {k k' : Over i₀} (f : k ⟶ k') :
    (productChartSystem X₀ T i₀ a₁).map f ≫ productChartPairMap X₀ a₀ g a₁ hg (T.map k'.hom) =
      productChartPairMap X₀ a₀ g a₁ hg (T.map k.hom) ≫ (productChartSystem X₀ T i₀ a₀).map f :=
  pullback.hom_ext
    (((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (productChartPairMap_fst X₀ a₀ g a₁ hg _)).trans <|
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (productChartSystem_map_fst X₀ T i₀ a₁ f))).trans
      ((Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (productChartSystem_map_fst X₀ T i₀ a₀ f)).trans
          (productChartPairMap_fst X₀ a₀ g a₁ hg _)).symm)
    (((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (productChartPairMap_snd X₀ a₀ g a₁ hg _)).trans
        (productChartSystem_map_snd X₀ T i₀ a₁ f)).trans
      ((Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (productChartSystem_map_snd X₀ T i₀ a₀ f)).trans <|
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (productChartPairMap_snd X₀ a₀ g a₁ hg _))).symm)

/-- The morphisms of charts induced by `g`, as morphisms of algebraic spaces, commute with the
transition maps of the charts. -/
theorem schemeSpaceMap_comp_productChartSpacePairMap {k k' : Over i₀} (f : k ⟶ k') :
    schemeSpaceMap ((productChartSystem X₀ T i₀ a₁).map f) ≫
        productChartSpacePairMap X₀ T i₀ a₀ g a₁ hg k' =
      productChartSpacePairMap X₀ T i₀ a₀ g a₁ hg k ≫
        schemeSpaceMap ((productChartSystem X₀ T i₀ a₀).map f) :=
  ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map
      (productChartSystem_map_comp_productChartPairMap X₀ T i₀ a₀ g a₁ hg f)).trans
      (yoneda.map_comp _ _)))

/-- **The kernel pair of the chart of a stage**, from a kernel pair of `a₀`. -/
theorem isPullback_productChartSpacePairMap {s₀ t₀ : R₀ ⟶ U₀}
    (hk : IsPullback (yoneda.map s₀) (yoneda.map t₀) a₀ a₀) (hs : yoneda.map s₀ ≫ a₀ = a₁)
    (ht : yoneda.map t₀ ≫ a₀ = a₁) (k : Over i₀) :
    IsPullback (productChartSpacePairMap X₀ T i₀ a₀ s₀ a₁ hs k).hom
      (productChartSpacePairMap X₀ T i₀ a₀ t₀ a₁ ht k).hom
      (productChartSpaceMap X₀ T i₀ a₀ k).hom (productChartSpaceMap X₀ T i₀ a₀ k).hom :=
  isPullback_productChartKernelPair X₀ a₀ hk a₁ hs ht (T.map k.hom)

variable (c : Cone T)

/-- The morphism of the charts of the cone point induced by `g`. -/
noncomputable def productChartConeSpacePairMap :
    schemeSpace (productChartCone X₀ T i₀ a₁ c).pt ⟶
      schemeSpace (productChartCone X₀ T i₀ a₀ c).pt :=
  schemeSpaceMap (productChartPairMap X₀ a₀ g a₁ hg (c.π.app i₀))

/-- The morphisms of charts induced by `g` commute with the projections from the charts of the cone
point. -/
theorem productChartCone_π_app_comp_productChartPairMap (k : Over i₀) :
    (productChartCone X₀ T i₀ a₁ c).π.app k ≫ productChartPairMap X₀ a₀ g a₁ hg (T.map k.hom) =
      productChartPairMap X₀ a₀ g a₁ hg (c.π.app i₀) ≫ (productChartCone X₀ T i₀ a₀ c).π.app k :=
  pullback.hom_ext
    (((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (productChartPairMap_fst X₀ a₀ g a₁ hg _)).trans <|
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (productChartCone_π_app_fst X₀ T i₀ a₁ c k))).trans
      ((Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (productChartCone_π_app_fst X₀ T i₀ a₀ c k)).trans
          (productChartPairMap_fst X₀ a₀ g a₁ hg _)).symm)
    (((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (productChartPairMap_snd X₀ a₀ g a₁ hg _)).trans
        (productChartCone_π_app_snd X₀ T i₀ a₁ c k)).trans
      ((Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (productChartCone_π_app_snd X₀ T i₀ a₀ c k)).trans <|
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (productChartPairMap_snd X₀ a₀ g a₁ hg _))).symm)

/-- The morphisms of charts induced by `g`, as morphisms of algebraic spaces, commute with the
projections from the charts of the cone point. -/
theorem productChartConeπ_comp_productChartSpacePairMap (k : Over i₀) :
    productChartConeπ X₀ T i₀ a₁ c k ≫ productChartSpacePairMap X₀ T i₀ a₀ g a₁ hg k =
      productChartConeSpacePairMap X₀ T i₀ a₀ g a₁ hg c ≫ productChartConeπ X₀ T i₀ a₀ c k :=
  ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map
      (productChartCone_π_app_comp_productChartPairMap X₀ T i₀ a₀ g a₁ hg c k)).trans
      (yoneda.map_comp _ _)))

end PairMap

/-! ### Fullness -/

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_productModuleLimit
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.Space

end
