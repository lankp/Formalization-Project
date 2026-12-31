/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/RecoveringMorphisms/RingedSiteHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.Faithful
import Mathlib.CategoryTheory.Comma.LocallySmall
import Preliminaries.ModulesOnSites.RingedToposHom
import Preliminaries.ModulesOnSites.RingedToposSmallModel
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The morphism of small étale ringed sites of a morphism of schemes

## Main definitions

* `AlgebraicGeometry.smallEtaleRingedSiteHom`: the morphism of ringed sites
  `(X_étale, 𝒪_X) ⟶ (Y_étale, 𝒪_Y)` of a morphism of schemes `X ⟶ Y`.

## Main results

* `AlgebraicGeometry.smallEtaleBaseChange_isMorphismOfSites_ringUniverse`: base change defines a
  morphism of sites.

## References

* [Stacks Project, Tag 021I](https://stacks.math.columbia.edu/tag/021I)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Conjugate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- If `V` and `W` are equivalences and `P₀` is left adjoint to `V ∘ R ∘ W`, then `W ∘ P₀ ∘ V` is
left adjoint to `R`. -/
private def conjugateAdjunction
    {A : Type u₁} [Category.{v₁} A] {A₀ : Type u₂} [Category.{v₂} A₀]
    {B₀ : Type u₃} [Category.{v₃} B₀] {E : Type u₄} [Category.{v₄} E]
    (V : A ⥤ A₀) (W : B₀ ⥤ E) (R : E ⥤ A) (P₀ : A₀ ⥤ B₀)
    [V.IsEquivalence] [W.IsEquivalence] (adj₀ : P₀ ⊣ W ⋙ R ⋙ V) :
    (V ⋙ P₀) ⋙ W ⊣ R :=
  have hiso : W.asEquivalence.inverse ⋙ ((W ⋙ R ⋙ V) ⋙ V.asEquivalence.inverse) ≅ R :=
    Functor.isoWhiskerLeft W.asEquivalence.inverse
        (Functor.associator W (R ⋙ V) V.asEquivalence.inverse) ≪≫
      W.asEquivalence.invFunIdAssoc ((R ⋙ V) ⋙ V.asEquivalence.inverse) ≪≫
      Functor.associator R V V.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft R V.asEquivalence.unitIso.symm ≪≫ R.rightUnitor
  ((V.asEquivalence.toAdjunction.comp adj₀).comp
    W.asEquivalence.toAdjunction).ofNatIsoRight hiso

end Conjugate

variable (B : BigEtaleSite.{u})

section RingUniverse

variable {S T : B.Scheme} (f : T ⟶ S)

/-- The étale topology on a small model of the small étale site. -/
private abbrev smallModelEtaleTopology (Z : B.Scheme) :
    GrothendieckTopology (SmallModel.{u} (SmallEtale B Z.obj Z.property)) :=
  RingedTopos.smallModelTopology (SmallEtale.topology B Z.obj Z.property)

/-- Base change on small models of the small étale sites. -/
private abbrev smallModelEtaleBaseChange :
    SmallModel.{u} (SmallEtale B S.obj S.property) ⥤
      SmallModel.{u} (SmallEtale B T.obj T.property) :=
  (equivSmallModel.{u} (SmallEtale B S.obj S.property)).inverse ⋙
    smallEtaleBaseChange B f ⋙ (equivSmallModel.{u} (SmallEtale B T.obj T.property)).functor

/-- Base change on the small models is continuous. -/
private instance isContinuous_smallModelEtaleBaseChange :
    (smallModelEtaleBaseChange B f).IsContinuous
      (smallModelEtaleTopology B S) (smallModelEtaleTopology B T) :=
  have : (smallEtaleBaseChange B f ⋙
      (equivSmallModel.{u} (SmallEtale B T.obj T.property)).functor).IsContinuous
      (SmallEtale.topology B S.obj S.property) (smallModelEtaleTopology B T) :=
    Functor.isContinuous_comp _ _ _ (SmallEtale.topology B T.obj T.property) _
  Functor.isContinuous_comp _ _ _ (SmallEtale.topology B S.obj S.property) _

/-- The limits of a right Kan extension from the small model to the small étale site exist. -/
private instance hasLimitsOfShape_structuredArrow_smallModelEtale_inverse_op
    (Z : B.Scheme) (W : (SmallEtale B Z.obj Z.property)ᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow W (equivSmallModel.{u} (SmallEtale B Z.obj Z.property)).inverse.op)
      (Type u) :=
  inferInstance

/-- The limits of a right Kan extension from the small étale site to the small model exist. -/
private instance hasLimitsOfShape_structuredArrow_smallModelEtale_functor_op
    (Z : B.Scheme) (W : (SmallModel.{u} (SmallEtale B Z.obj Z.property))ᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow W (equivSmallModel.{u} (SmallEtale B Z.obj Z.property)).functor.op)
      (Type u) :=
  inferInstance

/-- Restriction of sheaves of sets from the small étale site to the small model. -/
private abbrev smallModelEtaleRestrictSource (Z : B.Scheme) :
    Sheaf (SmallEtale.topology B Z.obj Z.property) (Type u) ⥤
      Sheaf (smallModelEtaleTopology B Z) (Type u) :=
  (equivSmallModel.{u} (SmallEtale B Z.obj Z.property)).inverse.sheafPushforwardContinuous
    (Type u) (smallModelEtaleTopology B Z) (SmallEtale.topology B Z.obj Z.property)

/-- Restriction of sheaves of sets from the small model to the small étale site. -/
private abbrev smallModelEtaleRestrictTarget (Z : B.Scheme) :
    Sheaf (smallModelEtaleTopology B Z) (Type u) ⥤
      Sheaf (SmallEtale.topology B Z.obj Z.property) (Type u) :=
  (equivSmallModel.{u} (SmallEtale B Z.obj Z.property)).functor.sheafPushforwardContinuous
    (Type u) (SmallEtale.topology B Z.obj Z.property) (smallModelEtaleTopology B Z)

/-- The direct image of sheaves of sets in the universe of the schemes. -/
private abbrev smallEtaleDirectImageRingUniverse :
    Sheaf (SmallEtale.topology B T.obj T.property) (Type u) ⥤
      Sheaf (SmallEtale.topology B S.obj S.property) (Type u) :=
  (smallEtaleBaseChange B f).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)

/-- The inverse image of sheaves of sets on the small models. -/
private abbrev smallModelEtalePullback :
    Sheaf (smallModelEtaleTopology B S) (Type u) ⥤ Sheaf (smallModelEtaleTopology B T) (Type u) :=
  (smallModelEtaleBaseChange B f).sheafPullback (Type u)
    (smallModelEtaleTopology B S) (smallModelEtaleTopology B T)

/-- The direct image on the small models is the direct image on the small étale sites. -/
private theorem sheafPushforwardContinuous_smallModelEtaleBaseChange :
    ((equivSmallModel.{u} (SmallEtale B T.obj T.property)).functor.sheafPushforwardContinuous
        (Type u) (SmallEtale.topology B T.obj T.property) (smallModelEtaleTopology B T)) ⋙
      ((smallEtaleBaseChange B f).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)) ⋙
      ((equivSmallModel.{u} (SmallEtale B S.obj S.property)).inverse.sheafPushforwardContinuous
        (Type u) (smallModelEtaleTopology B S) (SmallEtale.topology B S.obj S.property)) =
    (smallModelEtaleBaseChange B f).sheafPushforwardContinuous (Type u)
      (smallModelEtaleTopology B S) (smallModelEtaleTopology B T) := rfl

/-- Base change of étale schemes along `f : T ⟶ S` defines a morphism of sites, for sheaves of sets
in the universe of the schemes. -/
@[stacks 021I "small_etale_morphism at the universe of the structure rings"]
instance smallEtaleBaseChange_isMorphismOfSites_ringUniverse :
    IsMorphismOfSites.{u} (smallEtaleBaseChange B f)
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property) := by
  have hP₀ : PreservesFiniteLimits (smallModelEtalePullback B f) :=
    Functor.preservesFiniteLimits_sheafPullback _ _ _
  have : PreservesFiniteLimits
      (smallModelEtaleRestrictSource B S ⋙ smallModelEtalePullback B f) :=
    comp_preservesFiniteLimits _ _
  exact
    { __ := (inferInstance : (smallEtaleBaseChange B f).IsContinuous
        (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property))
      hasExactLeftAdjoint :=
        ⟨(smallModelEtaleRestrictSource B S ⋙ smallModelEtalePullback B f) ⋙
            smallModelEtaleRestrictTarget B T,
          ⟨conjugateAdjunction (smallModelEtaleRestrictSource B S)
            (smallModelEtaleRestrictTarget B T) (smallEtaleDirectImageRingUniverse B f)
            (smallModelEtalePullback B f)
            (((smallModelEtaleBaseChange B f).sheafAdjunctionContinuous (Type u)
                (smallModelEtaleTopology B S) (smallModelEtaleTopology B T)).ofNatIsoRight
              (eqToIso (sheafPushforwardContinuous_smallModelEtaleBaseChange B f).symm))⟩,
          comp_preservesFiniteLimits _ _⟩ }

end RingUniverse

/-- The morphism of ringed sites `(X_étale, 𝒪_X) ⟶ (Y_étale, 𝒪_Y)` of a morphism of schemes `X ⟶ Y`.
-/
@[stacks 070R "part (2): the morphism of ringed sites of the small étale sites of schemes"]
def smallEtaleRingedSiteHom {X Y : B.Scheme} (a : X ⟶ Y) :
    RingedSite.HomGeneral (smallEtaleRingedSite B X.obj X.property)
      (smallEtaleRingedSite B Y.obj Y.property) where
  u := smallEtaleBaseChange B a
  isMorphismOfSites := smallEtaleBaseChange_isMorphismOfSites_ringUniverse B a
  fsharp := structureSharp B a

/-- The functor of `smallEtaleRingedSiteHom` is base change. -/
@[simp]
theorem smallEtaleRingedSiteHom_u {X Y : B.Scheme} (a : X ⟶ Y) :
    (smallEtaleRingedSiteHom B a).u = smallEtaleBaseChange B a := rfl

/-- The map of structure sheaves of `smallEtaleRingedSiteHom` is `structureSharp`. -/
@[simp]
theorem smallEtaleRingedSiteHom_fsharp {X Y : B.Scheme} (a : X ⟶ Y) :
    (smallEtaleRingedSiteHom B a).fsharp = structureSharp B a := rfl

end AlgebraicGeometry
