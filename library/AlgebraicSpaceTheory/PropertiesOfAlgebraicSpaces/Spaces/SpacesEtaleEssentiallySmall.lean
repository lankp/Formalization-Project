/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposRingUniverse

/-!
# The spaces-étale site is essentially small

An algebraic space over `S` is the quotient of a scheme by an étale equivalence relation, and the
schemes of the big fppf site form an essentially small category.  So algebraic spaces form an
essentially small category in the universe `u` of the schemes, and so does the spaces-étale site of
an algebraic space.  It follows that the morphism of small étale topoi exists for sheaves of sets in
`Type u`.

## Main definitions

* `AlgebraicGeometry.Space.PresentationData`, `AlgebraicGeometry.Space.presentationModel`: pairs of
  morphisms in a small model of the big fppf site, and their quotient sheaves.
* `AlgebraicGeometry.Space.spacesToposMorphismTypeU`: the morphism of spaces-étale topoi in `Type
  u`.
* `AlgebraicGeometry.Space.smallEtaleToposEquivTypeU`: the equivalence of the two étale topoi in
  `Type u`.
* `AlgebraicGeometry.Space.smallToposMorphismTypeU`: the morphism of small étale topoi in `Type u`.

## Main results

* `AlgebraicGeometry.Space.essentiallySmall_algebraicSpaces`: algebraic spaces over `S` form an
  essentially small category.
* `AlgebraicGeometry.Space.essentiallySmall_spacesEtale`: the spaces-étale site is essentially
  small.
* `AlgebraicGeometry.Space.preservesFiniteLimits_sheafPullback_spacesBaseChange`: the inverse image
  of the spaces-étale topoi in `Type u` is left exact.

## Implementation notes

Left exactness of the inverse image is known for sheaves in the universe of the site.  It is proved
on small models of the sites and transported along the equivalences.

## References

* [Stacks Project, Tag 00X5](https://stacks.math.columbia.edu/tag/00X5)
* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

/-- Let `V` and `W` be equivalences and let `P₀` be a left exact left adjoint of `W ⋙ R ⋙ V`. Then
every left adjoint of `R` is left exact. -/
theorem CategoryTheory.Adjunction.preservesFiniteLimits_of_conjugate
    {A : Type u₁} [Category.{v₁} A] {A₀ : Type u₂} [Category.{v₂} A₀]
    {B₀ : Type u₃} [Category.{v₃} B₀] {C : Type u₄} [Category.{v₄} C]
    (V : A ⥤ A₀) (W : B₀ ⥤ C) (R : C ⥤ A) (P₀ : A₀ ⥤ B₀)
    [V.IsEquivalence] [W.IsEquivalence] (hP₀ : PreservesFiniteLimits P₀)
    (adj₀ : P₀ ⊣ W ⋙ R ⋙ V) {L : A ⥤ C} (adjL : L ⊣ R) :
    PreservesFiniteLimits L :=
  have hiso : W.asEquivalence.inverse ⋙ ((W ⋙ R ⋙ V) ⋙ V.asEquivalence.inverse) ≅ R :=
    Functor.isoWhiskerLeft W.asEquivalence.inverse
        (Functor.associator W (R ⋙ V) V.asEquivalence.inverse) ≪≫
      W.asEquivalence.invFunIdAssoc ((R ⋙ V) ⋙ V.asEquivalence.inverse) ≪≫
      Functor.associator R V V.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft R V.asEquivalence.unitIso.symm ≪≫ R.rightUnitor
  have adj' : (V ⋙ P₀) ⋙ W ⊣ R :=
    ((V.asEquivalence.toAdjunction.comp adj₀).comp
      W.asEquivalence.toAdjunction).ofNatIsoRight hiso
  have : PreservesFiniteLimits (V ⋙ P₀) :=
    have := hP₀
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits ((V ⋙ P₀) ⋙ W) := comp_preservesFiniteLimits _ _
  preservesFiniteLimits_of_natIso (Adjunction.leftAdjointUniq adjL adj').symm

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Essential smallness -/

/-- Two parallel morphisms in a small model of the big fppf site of `S`. -/
abbrev PresentationData : Type u :=
  Σ V : SmallModel.{u} (BigFppfOver B S hS) × SmallModel.{u} (BigFppfOver B S hS),
    (V.1 ⟶ V.2) × (V.1 ⟶ V.2)

/-- The quotient sheaf of a pair of morphisms: the coequalizer of the represented sheaves. -/
noncomputable def presentationModel (i : PresentationData B S hS) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (coequalizer
      ((BigFppfOver.topology B S hS).yoneda.map
        ((equivSmallModel.{u} (BigFppfOver B S hS)).inverse.map i.2.1))
      ((BigFppfOver.topology B S hS).yoneda.map
        ((equivSmallModel.{u} (BigFppfOver B S hS)).inverse.map i.2.2))).obj

/-- Let `p` be a coequalizer of the images under `L` of two morphisms, and let `E` be a functor
isomorphic to the identity. Then the target of `p` is the coequalizer of the images under
`E ⋙ L`. -/
private theorem nonempty_iso_coequalizer_map {C : Type*} [Category* C] {A : Type*} [Category* A]
    (L : C ⥤ A) {E : C ⥤ C} (η : 𝟭 C ≅ E) {R U : C} (s t : R ⟶ U) {X : A} (p : L.obj U ⟶ X)
    (hw : L.map s ≫ p = L.map t ≫ p) (h : IsColimit (Cofork.ofπ p hw))
    [HasCoequalizer (L.map (E.map s)) (L.map (E.map t))] :
    Nonempty (X ≅ coequalizer (L.map (E.map s)) (L.map (E.map t))) := by
  have : HasCoequalizer (L.map s) (L.map t) := ⟨⟨_, h⟩⟩
  have hη (k : R ⟶ U) : L.map k ≫ L.map (η.hom.app U) = L.map (η.hom.app R) ≫ L.map (E.map k) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (η.hom.naturality k)).trans (L.map_comp _ _))
  exact ⟨h.coconePointUniqueUpToIso (coequalizerIsCoequalizer _ _) ≪≫
    HasColimit.isoOfNatIso
      (parallelPair.ext (L.mapIso (η.app R)) (L.mapIso (η.app U)) (hη s) (hη t))⟩

/-- Being an algebraic space over `S` is an essentially small property of presheaves on the big fppf
site of `S`. -/
theorem essentiallySmall_isAlgebraicSpace :
    ObjectProperty.EssentiallySmall.{u}
      (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F) := by
  refine ⟨ObjectProperty.ofObj (presentationModel B S hS), inferInstance, fun F hF ↦ ?_⟩
  obtain ⟨U, f, hsurj, hetale⟩ := hF.exists_atlas
  obtain ⟨R, s, t, hR⟩ : ∃ (R : BigFppfOver B S hS) (s t : R ⟶ U),
      IsPullback (yoneda.map s) (yoneda.map t) f f :=
    ⟨hsurj.rep.pullback f, hsurj.rep.fst' f, hsurj.rep.snd f, hsurj.rep.isPullback' f⟩
  obtain ⟨hRsh, hUsh, ⟨hcolim⟩⟩ :=
    isCoequalizer_of_surjectiveEtale B S hS f s t hR hF hsurj hetale
  let J := BigFppfOver.topology B S hS
  let e := equivSmallModel.{u} (BigFppfOver B S hS)
  let ff : J.yoneda.obj U ⟶ (⟨F, hF.isSheaf⟩ : Sheaf J (Type u)) := ⟨f⟩
  obtain ⟨i⟩ := nonempty_iso_coequalizer_map J.yoneda e.unitIso s t ff
    (Sheaf.hom_ext hR.w) hcolim
  exact ⟨presentationModel B S hS ⟨(e.functor.obj R, e.functor.obj U),
      (e.functor.map s, e.functor.map t)⟩, ObjectProperty.ofObj_apply _ _,
    ⟨(sheafToPresheaf J (Type u)).mapIso i⟩⟩

/-- The category of algebraic spaces over `S` is essentially small. -/
instance essentiallySmall_algebraicSpaces : EssentiallySmall.{u} (AlgebraicSpaces B S hS) :=
  have := essentiallySmall_isAlgebraicSpace B S hS
  inferInstance

/-- The slices of the category of algebraic spaces over `S` are essentially small. -/
instance essentiallySmall_over_algebraicSpaces (X : AlgebraicSpaces B S hS) :
    EssentiallySmall.{u} (Over X) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 (AlgebraicSpaces B S hS)) X))

/-- The spaces-étale site of an algebraic space is essentially small. -/
@[stacks 03G0 "the set-theoretic condition: the site is essentially small"]
instance essentiallySmall_spacesEtale (X : AlgebraicSpaces B S hS) :
    EssentiallySmall.{u} (SpacesEtale B S hS X) :=
  essentiallySmall_of_fully_faithful (SpacesEtale.inclusion B S hS X)

/-! ### The morphism of topoi in the universe of the schemes -/

section Descent

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Base change on the spaces-étale sites preserves finite limits. -/
instance preservesFiniteLimits_spacesBaseChange :
    PreservesFiniteLimits (spacesBaseChange B S hS f).functor :=
  have := (SpacesEtale.isTerminalFinal B S hS Y).hasTerminal
  have := Functor.preservesLimitsOfShape_pempty_of_isTerminal
    (spacesBaseChange B S hS f).functor (SpacesEtale.isTerminalFinal B S hS Y)
    (isTerminalSpacesBaseChangeIdObj B S hS f)
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- Base change on the spaces-étale sites is representably flat. -/
instance representablyFlat_spacesBaseChange :
    RepresentablyFlat (spacesBaseChange B S hS f).functor :=
  have := (SpacesEtale.isTerminalFinal B S hS Y).hasTerminal
  have : HasFiniteLimits (SpacesEtale B S hS Y) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  flat_of_preservesFiniteLimits _

/-- The étale topology on a small model of the spaces-étale site. -/
noncomputable abbrev smallModelTopology (Z : AlgebraicSpaces B S hS) :
    GrothendieckTopology (SmallModel.{u} (SpacesEtale B S hS Z)) :=
  (equivSmallModel.{u} (SpacesEtale B S hS Z)).inverse.inducedTopology
    (SpacesEtale.topology B S hS Z)

/-- Base change on small models of the spaces-étale sites. -/
noncomputable abbrev smallModelBaseChange :
    SmallModel.{u} (SpacesEtale B S hS Y) ⥤ SmallModel.{u} (SpacesEtale B S hS X) :=
  (equivSmallModel.{u} (SpacesEtale B S hS Y)).inverse ⋙
    (spacesBaseChange B S hS f).functor ⋙
      (equivSmallModel.{u} (SpacesEtale B S hS X)).functor

/-- Base change on the small models is continuous. -/
instance isContinuous_smallModelBaseChange : (smallModelBaseChange B S hS f).IsContinuous
    (smallModelTopology B S hS Y) (smallModelTopology B S hS X) :=
  have : ((spacesBaseChange B S hS f).functor ⋙
      (equivSmallModel.{u} (SpacesEtale B S hS X)).functor).IsContinuous
      (SpacesEtale.topology B S hS Y) (smallModelTopology B S hS X) :=
    Functor.isContinuous_comp _ _ _ (SpacesEtale.topology B S hS X) _
  Functor.isContinuous_comp _ _ _ (SpacesEtale.topology B S hS Y) _

/-- The comma categories of the inclusion of the small model have limits of sets. -/
instance hasLimitsOfShape_structuredArrow_smallModel_inverse_op
    (Z : AlgebraicSpaces B S hS) (W : (SpacesEtale B S hS Z)ᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow W (equivSmallModel.{u} (SpacesEtale B S hS Z)).inverse.op) (Type u) :=
  have : EssentiallySmall.{u}
      (StructuredArrow W (equivSmallModel.{u} (SpacesEtale B S hS Z)).inverse.op) :=
    inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The comma categories of the functor to the small model have limits of sets. -/
instance hasLimitsOfShape_structuredArrow_smallModel_functor_op
    (Z : AlgebraicSpaces B S hS) (W : (SmallModel.{u} (SpacesEtale B S hS Z))ᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow W (equivSmallModel.{u} (SpacesEtale B S hS Z)).functor.op) (Type u) :=
  have : EssentiallySmall.{u}
      (StructuredArrow W (equivSmallModel.{u} (SpacesEtale B S hS Z)).functor.op) :=
    inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The inverse image of the spaces-étale topoi in `Type u` is left exact. -/
instance preservesFiniteLimits_sheafPullback_spacesBaseChange :
    PreservesFiniteLimits ((spacesBaseChange B S hS f).functor.sheafPullback (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) :=
  Adjunction.preservesFiniteLimits_of_conjugate
    (V := (equivSmallModel.{u} (SpacesEtale B S hS Y)).inverse.sheafPushforwardContinuous
      (Type u) (smallModelTopology B S hS Y) (SpacesEtale.topology B S hS Y))
    (W := (equivSmallModel.{u} (SpacesEtale B S hS X)).functor.sheafPushforwardContinuous
      (Type u) (SpacesEtale.topology B S hS X) (smallModelTopology B S hS X))
    (R := (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X))
    (P₀ := (smallModelBaseChange B S hS f).sheafPullback (Type u)
      (smallModelTopology B S hS Y) (smallModelTopology B S hS X))
    (Functor.preservesFiniteLimits_sheafPullback _ _ _)
    ((smallModelBaseChange B S hS f).sheafAdjunctionContinuous (Type u)
      (smallModelTopology B S hS Y) (smallModelTopology B S hS X))
    ((spacesBaseChange B S hS f).functor.sheafAdjunctionContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X))

/-- The morphism of spaces-étale topoi of a morphism `f : X ⟶ Y`, for sheaves of sets in `Type u`.
-/
noncomputable def spacesToposMorphismTypeU :
    MorphismOfTopoi (Sheaf (SpacesEtale.topology B S hS X) (Type u))
      (Sheaf (SpacesEtale.topology B S hS Y) (Type u)) where
  pushforward := (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  inverseImage := (spacesBaseChange B S hS f).functor.sheafPullback (Type u)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  adj := (spacesBaseChange B S hS f).functor.sheafAdjunctionContinuous (Type u)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  preservesFiniteLimits := inferInstance

/-- The equivalence between the spaces-étale topos and the small étale topos, for sheaves of sets in
`Type u`. -/
noncomputable def smallEtaleToposEquivTypeU (Z : AlgebraicSpaces B S hS) :
    Sheaf (SpacesEtale.topology B S hS Z) (Type u) ≌
      Sheaf (SmallEtale.topology B S hS Z.1) (Type u) :=
  ((comparisonFunctor B S hS Z).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S hS Z.1) (SpacesEtale.topology B S hS Z)).asEquivalence

/-- The morphism of small étale topoi of a morphism `f : X ⟶ Y`, for sheaves of sets in `Type u`. -/
noncomputable def smallToposMorphismTypeU :
    MorphismOfTopoi (Sheaf (SmallEtale.topology B S hS X.1) (Type u))
      (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) :=
  (spacesToposMorphismTypeU B S hS f).transport
    (smallEtaleToposEquivTypeU B S hS X) (smallEtaleToposEquivTypeU B S hS Y)

/-- The direct image of `smallToposMorphismTypeU f` corresponds to that of the morphism of
spaces-étale topoi. -/
noncomputable def smallToposMorphismTypeUComparison :
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)) ⋙
        (smallToposMorphismTypeU B S hS f).pushforward ≅
      ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  MorphismOfTopoi.transportPushforwardComparison _ _ _

end Descent

end AlgebraicGeometry.Space

end
