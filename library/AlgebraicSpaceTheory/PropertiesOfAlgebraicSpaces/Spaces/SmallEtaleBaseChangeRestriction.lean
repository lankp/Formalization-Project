/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The direct image along a representable morphism and base change of charts

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingSheaf`: the structure sheaf of the small étale site of an
  algebraic space, as a sheaf of rings.
* `AlgebraicGeometry.Space.smallBaseChangeProjection`: the projection `V ×_Y X ⟶ V` as a natural
  transformation in the chart `V`.
* `AlgebraicGeometry.Space.smallBaseChangeSharpCommRingCat`: the homomorphism `𝒪_Y ⟶ f_*𝒪_X` of a
  representable morphism, for sheaves of commutative rings.
* `AlgebraicGeometry.Space.smallBaseChangeSharp`: the homomorphism `𝒪_Y ⟶ f_*𝒪_X` of a representable
  morphism, for sheaves of rings.
* `AlgebraicGeometry.Space.smallBaseChangeModulePushforward`: the direct image of modules along a
  representable morphism, given by base change of charts.
* `AlgebraicGeometry.Space.smallEtaleDirectImageIsoSheafPushforward`: the direct image of sheaves of
  sets along a representable morphism is given by base change of charts.

## Main results

* `AlgebraicGeometry.Space.preservesPullbacks_comparisonFunctor`: the functor from charts to étale
  spaces preserves fibre products.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe m u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The structure sheaf of rings over the small étale topology -/

/-- The structure sheaf of the small étale site of an algebraic space, as a sheaf of rings. -/
noncomputable abbrev smallEtaleRingSheaf (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) : Sheaf (SmallEtale.topology B S hS F) RingCat.{u} :=
  (sheafCompose (SmallEtale.topology B S hS F) (forget₂ CommRingCat.{u} RingCat.{u})).obj
    (structureSheaf B S hS F hF)

/-! ### Fibre products -/

/-- The functor from charts to étale spaces preserves fibre products. -/
theorem preservesPullbacks_comparisonFunctor (X : AlgebraicSpaces B S hS) :
    PreservesLimitsOfShape WalkingCospan (comparisonFunctor B S hS X) := by
  have h₀ : PreservesLimitsOfShape WalkingCospan
      ((SmallEtale.inclusion B S hS X.1 ⋙ chartFunctor B S hS X) ⋙
        (Over.forget X ⋙ ObjectProperty.ι
          (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))) := by
    rw [show (SmallEtale.inclusion B S hS X.1 ⋙ chartFunctor B S hS X) ⋙
        (Over.forget X ⋙ ObjectProperty.ι
          (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F)) =
        SmallEtale.toOver B S hS X.1 ⋙ yoneda from rfl]
    infer_instance
  have h₁ : PreservesLimitsOfShape WalkingCospan
      (SmallEtale.inclusion B S hS X.1 ⋙ chartFunctor B S hS X) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget X ⋙ ObjectProperty.ι _)
  have h₂ : PreservesLimitsOfShape WalkingCospan
      (comparisonFunctor B S hS X ⋙ SpacesEtale.inclusion B S hS X) :=
    preservesLimitsOfShape_of_natIso (J := WalkingCospan)
      (ObjectProperty.liftCompιIso (IsEtaleOver B S hS X)
        (SmallEtale.inclusion B S hS X.1 ⋙ chartFunctor B S hS X)
        (fun U ↦ isEtale_of_presheaf_etale B S hS U.2)).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (SpacesEtale.inclusion B S hS X)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### The structure map of small-chart base change -/

/-- The projection `V ×_Y X ⟶ V` as a natural transformation in the chart `V`. -/
noncomputable def smallBaseChangeProjection (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    smallBaseChange B S hS f hf ⋙ SmallEtale.toOver B S hS X.1 ⟶
      SmallEtale.toOver B S hS Y.1 where
  app V := hf.snd V.1.hom
  naturality _ _ k := smallBaseChange_map_snd B S hS f hf k

/-- The homomorphism `𝒪_Y ⟶ f_*𝒪_X` of a representable morphism, for sheaves of commutative rings.
-/
noncomputable def smallBaseChangeSharpCommRingCat (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    structureSheaf B S hS Y.1 Y.2 ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (structureSheaf B S hS X.1 X.2) where
  hom := Functor.whiskerRight (NatTrans.op (smallBaseChangeProjection B S hS f hf))
    ((BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ)

/-- The homomorphism `𝒪_Y ⟶ f_*𝒪_X` of a representable morphism, for sheaves of rings. -/
noncomputable def smallBaseChangeSharp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    smallEtaleRingSheaf B S hS Y.1 Y.2 ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (smallEtaleRingSheaf B S hS X.1 X.2) :=
  (sheafCompose (SmallEtale.topology B S hS Y.1)
    (forget₂ CommRingCat.{u} RingCat.{u})).map (smallBaseChangeSharpCommRingCat B S hS f hf)

/-- The direct image of modules along a representable morphism, given by base change of charts. -/
noncomputable def smallBaseChangeModulePushforward (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    SheafOfModules.{m} (smallEtaleRingSheaf B S hS X.1 X.2) ⥤
      SheafOfModules.{m} (smallEtaleRingSheaf B S hS Y.1 Y.2) :=
  SheafOfModules.pushforward (smallBaseChangeSharp B S hS f hf)

/-! ### The direct image of sheaves of sets along a representable morphism -/

/-- The direct image of sheaves of sets along a representable morphism is given by base change of
charts. -/
@[sga "4½ Arcata 2.3.3" "more general"]
noncomputable def smallEtaleDirectImageIsoSheafPushforward (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    smallEtaleDirectImage B S hS f ≅
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  Functor.isoWhiskerLeft (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse
      (smallBaseChangePushforwardIsoTypeU B S hS f hf).symm ≪≫
    (smallEtaleComparisonRestriction B S hS X).asEquivalence.invFunIdAssoc _

end AlgebraicGeometry.Space

end
