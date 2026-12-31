/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleCohomologyFilteredColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyAffineCriterion
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.HigherPushforwardBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.SitesAndSheaves.UniverseLiftInjectives
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Filtered colimits and étale cohomology of an algebraic space

On a quasi-compact and quasi-separated algebraic space `X`, the cohomology of abelian sheaves on the
small étale site commutes with filtered colimits.

## Main results

* `AlgebraicGeometry.Space.isIso_colimit_post_rightDerived_globalSections`: the morphism
  `colim H^p(X, F_i) ⟶ H^p(X, colim F_i)` is an isomorphism.

## Implementation notes

The index category lies in any universe. The statement for the universe of the site is extended to
it by the lift of universes, which preserves injective abelian groups and sheafification.

## References

* [Stacks Project, Tag 073E](https://stacks.math.columbia.edu/tag/073E)
* [Stacks Project, Tag 0739](https://stacks.math.columbia.edu/tag/0739)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section

universe v

/-- A functor that preserves limits commutes with the right adjoint of the evaluation at an object
of a small category. -/
private noncomputable def evaluationRightAdjointCompIso
    {C : Type u} [SmallCategory C] {A D : Type*} [Category* A] [Category* D]
    [HasLimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} D]
    (G : A ⥤ D) [PreservesLimitsOfSize.{u, u} G] (c : C) (a : A) :
    (evaluationRightAdjoint A c).obj a ⋙ G ≅
      (evaluationRightAdjoint D c).obj (G.obj a) := by
  refine NatIso.ofComponents (fun t ↦ PreservesProduct.iso G (fun _ : t ⟶ c ↦ a))
    fun f ↦ Pi.hom_ext _ _ fun g ↦ ?_
  dsimp [evaluationRightAdjoint, getLimitCone]
  simp only [Category.assoc, piComparison_comp_π, limit.lift_π,
    ← G.map_comp, Fan.mk_π_app]

/-- Let `G` preserve limits and injective objects. Then composition with `G` preserves injective
functors on a small category. -/
lemma whiskeringRight_preservesInjectiveObjects
    {C : Type u} [SmallCategory C] {A D : Type*} [Category* A] [Category* D]
    [HasLimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} D] [EnoughInjectives A]
    (G : A ⥤ D) [G.PreservesInjectiveObjects] [PreservesLimitsOfSize.{u, u} G] :
    ((Functor.whiskeringRight C A D).obj G).PreservesInjectiveObjects := by
  let W := (Functor.whiskeringRight C A D).obj G
  refine ⟨fun {F} hF ↦ ?_⟩
  let Q (c : C) := (evaluationRightAdjoint A c).obj (Injective.under (F.obj c))
  let a (c : C) : F ⟶ Q c :=
    ((evaluationAdjunctionLeft A c).homEquiv F _)
      (Injective.ι (F.obj c))
  let i : F ⟶ ∏ᶜ Q := Pi.lift a
  have hi (c : C) : i.app c ≫ (Pi.π Q c).app c ≫
      (evaluationAdjunctionLeft A c).counit.app (Injective.under (F.obj c)) =
        Injective.ι (F.obj c) := by
    rw [← Category.assoc]
    have hh := congrArg (fun k : F ⟶ Q c ↦ k.app c) (Pi.lift_comp_π a c)
    change i.app c ≫ (Pi.π Q c).app c = (a c).app c at hh
    rw [hh]
    exact ((evaluationAdjunctionLeft A c).homEquiv F _).symm_apply_apply
      (Injective.ι (F.obj c))
  have : Mono i := by
    have (c : C) : Mono (i.app c) := mono_of_mono_fac (hi c)
    exact NatTrans.mono_of_mono_app i
  have := hF
  let r : Retract F (∏ᶜ Q) :=
    ⟨i, Injective.factorThru (𝟙 F) i, Injective.comp_factorThru (𝟙 F) i⟩
  have (c : C) : Injective (W.obj (Q c)) := by
    have : Injective ((evaluationRightAdjoint D c).obj
        (G.obj (Injective.under (F.obj c)))) :=
      (evaluationAdjunctionLeft D c).map_injective _ inferInstance
    exact Injective.of_iso (evaluationRightAdjointCompIso G c _).symm inferInstance
  have : Injective (W.obj (∏ᶜ Q)) :=
    Injective.of_iso (asIso (piComparison W Q)).symm inferInstance
  exact (r.map W).injective

/-- Let `G` preserve limits and injective objects. Then composition with `G` preserves injective
sheaves. -/
lemma sheafCompose_preservesInjectiveObjects
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {A D : Type*} [Category* A] [Category* D]
    [HasLimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} D] [EnoughInjectives A]
    [HasSheafify J A] [HasSheafify J D]
    (G : A ⥤ D) [G.PreservesInjectiveObjects] [PreservesLimitsOfSize.{u, u} G] :
    (sheafCompose J G).PreservesInjectiveObjects := by
  have := whiskeringRight_preservesInjectiveObjects (C := Cᵒᵖ) G
  refine ⟨fun {F} hF ↦ ?_⟩
  have : Injective F.obj := (sheafificationAdjunction J A).map_injective _ hF
  have : Injective (F.obj ⋙ G) :=
    ((Functor.whiskeringRight Cᵒᵖ A D).obj G).injective_obj F.obj
  exact Functor.injective_of_map_injective (sheafToPresheaf J D) this

/-- A functor on a reflective subcategory preserves the colimits that its composite with the
reflection preserves. -/
private lemma preservesColimitsOfShape_of_reflective
    {P S T I : Type*} [Category* P] [Category* S] [Category* T] [Category* I]
    {L : P ⥤ S} {R : S ⥤ P} (adj : L ⊣ R) [R.Full] [R.Faithful]
    [HasColimitsOfShape I P] (G : S ⥤ T) [PreservesColimitsOfShape I (L ⋙ G)] :
    PreservesColimitsOfShape I G where
  preservesColimit {F} := by
    have := adj.leftAdjoint_preservesColimits
    let e : (F ⋙ R) ⋙ L ≅ F := Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ Functor.rightUnitor F
    have : PreservesColimit ((F ⋙ R) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (F ⋙ R)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (F ⋙ R)))
    exact preservesColimit_of_iso_diagram G e

/-- Composition of sheaves with a functor that preserves colimits and sheafification preserves these
colimits. -/
lemma sheafCompose_preservesColimitsOfShape
    {C I : Type*} [Category* C] [Category* I] (J : GrothendieckTopology C)
    {A D : Type*} [Category* A] [Category* D]
    [HasColimitsOfShape I A] [HasSheafify J A] [HasSheafify J D]
    (G : A ⥤ D) [J.HasSheafCompose G] [J.PreservesSheafification G]
    [PreservesColimitsOfShape I G] : PreservesColimitsOfShape I (sheafCompose J G) := by
  have : PreservesColimitsOfShape I (presheafToSheaf J A ⋙ sheafCompose J G) :=
    preservesColimitsOfShape_of_natIso
      (sheafComposeNatIso J G (sheafificationAdjunction J A) (sheafificationAdjunction J D))
  exact preservesColimitsOfShape_of_reflective (sheafificationAdjunction J A) _

/-- Composition of sheaves with a functor that preserves limits preserves these limits. -/
lemma sheafCompose_preservesLimitsOfShape
    {C I : Type*} [Category* C] [Category* I] (J : GrothendieckTopology C)
    {A D : Type*} [Category* A] [Category* D]
    [HasLimitsOfShape I A] [HasSheafify J A]
    (G : A ⥤ D) [J.HasSheafCompose G] [PreservesLimitsOfShape I G] :
    PreservesLimitsOfShape I (sheafCompose J G) := by
  have : PreservesLimitsOfShape I (sheafCompose J G ⋙ sheafToPresheaf J D) :=
    inferInstanceAs (PreservesLimitsOfShape I
      (sheafToPresheaf J A ⋙ (Functor.whiskeringRight Cᵒᵖ A D).obj G))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J D)

/-- Presheaves of abelian groups in a universe above that of a small site have a left exact
sheafification. -/
private theorem largeAbSheafify {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : HasSheafify J Ab.{max u w} :=
  have _ : EssentiallySmall.{max u w} C := essentiallySmall_lift.{w, u} C
  hasSheafify_addCommGrpCat_of_essentiallySmall.{max u w, u, u} J

attribute [local instance] largeAbSheafify

/-- The lift of universes of abelian groups preserves sheafification on a small site. -/
private lemma ulift_preservesSheafification {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} := by
  have : PreservesLimitsOfSize.{u, u} (forget Ab.{max u w}) :=
    preservesLimitsOfSize_shrink (forget Ab.{max u w})
  have : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink (forget Ab.{max u w})
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ
      (forget Ab.{max u w}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  exact GrothendieckTopology.instPreservesSheafification J AddCommGrpCat.uliftFunctor.{w, u}

/-- Let `G` reflect isomorphisms and preserve the colimit of `F ⋙ H`. If `F ⋙ H ⋙ G` has the colimit
of `F` as colimit, then so has `F ⋙ H`. -/
private lemma isIso_colimit_post_of_comp {I A D E : Type*} [Category* I] [Category* A]
    [Category* D] [Category* E] (F : I ⥤ A) (H : A ⥤ D) (G : D ⥤ E)
    [HasColimit F] [HasColimit (F ⋙ H)] [HasColimit (F ⋙ H ⋙ G)] [HasColimit ((F ⋙ H) ⋙ G)]
    [PreservesColimit (F ⋙ H) G] [G.ReflectsIsomorphisms] (h : IsIso (colimit.post F (H ⋙ G))) :
    IsIso (colimit.post F H) := by
  have : IsIso (colimit.post (F ⋙ H) G ≫ G.map (colimit.post F H)) := by
    rw [colimit.post_post]
    exact h
  have : IsIso (G.map (colimit.post F H)) :=
    IsIso.of_isIso_comp_left (colimit.post (F ⋙ H) G) _
  exact isIso_of_reflects_iso (colimit.post F H) G

/-- Let `B` be a set of objects of a small site as in
`isIso_colimit_post_rightDerived_sheafSections_anySize`. For `U` in `B`, the cohomology `H^p(U, -)`
commutes with filtered colimits over an index category in the universe `w`, for sheaves of abelian
groups in the universe `max u w`. -/
private lemma isIso_colimit_post_rightDerived_sheafSections_max
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (B : Set C) (Cov : ∀ U : C, Set (PreZeroHypercover.{v} U))
    (hCov : ∀ U E, Cov U E → E.sieve₀ ∈ J U)
    (hfinite : ∀ U E, Cov U E → DCAG.Cohomology.HasIntersectionsIn B E)
    (hcofinal : ∀ U, B U → ∀ S ∈ J U, ∃ E, Cov U E ∧ E.sieve₀ ≤ S)
    (p : ℕ) (U : C) (hU : B U) {I : Type w} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf J Ab.{max u w}) :
    letI : EnoughInjectives (Sheaf J Ab.{max u w}) :=
      (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u w} J Ab.{max u w}).enoughInjectives
    IsIso (colimit.post F
      (((sheafSections J Ab.{max u w}).obj (Opposite.op U)).rightDerived p)) := by
  let : EnoughInjectives (Sheaf J Ab.{max u w}) :=
    (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u w} J Ab.{max u w}).enoughInjectives
  let H := (sheafSections J Ab.{max u w}).obj (Opposite.op U)
  let eI : I ≌ AsSmall.{u} I := AsSmall.equiv
  have : IsFiltered (AsSmall.{u} I) := IsFiltered.of_equivalence eI
  have : IsIso (colimit.post (eI.symm.functor ⋙ F) (H.rightDerived p)) :=
    DCAG.Cohomology.isIso_colimit_post_rightDerived_sheafSections_largeCoefficients J B Cov
      hCov hfinite hcofinal p U hU (eI.symm.functor ⋙ F)
  exact DCAG.Cohomology.ColimitsOfCohomology.isIso_colimit_post_of_equivalence_reindex eI.symm
    F (H.rightDerived p)

/-- Let `B` be a set of objects of a small site with finite coverings by objects of `B` that refine
every covering of an object of `B` and whose intersections lie in `B`. For `U` in `B`, the
cohomology `H^p(U, -)` commutes with filtered colimits over index categories in any universe. -/
private lemma isIso_colimit_post_rightDerived_sheafSections_anySize
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (B : Set C) (Cov : ∀ U : C, Set (PreZeroHypercover.{v} U))
    (hCov : ∀ U E, Cov U E → E.sieve₀ ∈ J U)
    (hfinite : ∀ U E, Cov U E → DCAG.Cohomology.HasIntersectionsIn B E)
    (hcofinal : ∀ U, B U → ∀ S ∈ J U, ∃ E, Cov U E ∧ E.sieve₀ ≤ S)
    (p : ℕ) (U : C) (hU : B U)
    {I : Type w} [SmallCategory I] [IsFiltered I] [HasColimitsOfShape I Ab.{u}]
    (F : I ⥤ Sheaf J Ab.{u}) :
    letI : EnoughInjectives (Sheaf J Ab.{u}) := IsGrothendieckAbelian.enoughInjectives
    IsIso (colimit.post F (((sheafSections J Ab.{u}).obj (Opposite.op U)).rightDerived p)) := by
  let : EnoughInjectives (Sheaf J Ab.{u}) := IsGrothendieckAbelian.enoughInjectives
  let : EnoughInjectives (Sheaf J Ab.{max u w}) :=
    (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u w} J Ab.{max u w}).enoughInjectives
  let G := AddCommGrpCat.uliftFunctor.{w, u}
  have : G.PreservesInjectiveObjects := inferInstance
  have : J.PreservesSheafification G := ulift_preservesSheafification J
  let L := sheafCompose J G
  have : L.Additive := ⟨rfl⟩
  have : L.PreservesInjectiveObjects := sheafCompose_preservesInjectiveObjects J G
  have : PreservesFiniteLimits L :=
    ⟨fun _ _ _ ↦ sheafCompose_preservesLimitsOfShape J G⟩
  have : PreservesFiniteColimits L :=
    ⟨fun _ _ _ ↦ sheafCompose_preservesColimitsOfShape J G⟩
  have : PreservesColimitsOfShape I L := sheafCompose_preservesColimitsOfShape J G
  let H := (sheafSections J Ab.{u}).obj (Opposite.op U)
  let H' := (sheafSections J Ab.{max u w}).obj (Opposite.op U)
  have := isIso_colimit_post_rightDerived_sheafSections_max J B Cov hCov hfinite hcofinal p U hU
    (F ⋙ L)
  have : IsIso (colimit.post F (L ⋙ H'.rightDerived p)) := by
    rw [← colimit.post_post]
    infer_instance
  let a : L ⋙ H'.rightDerived p ≅ H.rightDerived p ⋙ G :=
    (DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso L H' p).symm ≪≫
      DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso (Iso.refl _) p ≪≫
        CategoryTheory.Functor.rightDerivedCompIso H G p
  have : IsIso (colimit.post F (H.rightDerived p ⋙ G)) :=
    CategoryTheory.Limits.isIso_colimit_post_of_natIso F a.symm
  exact isIso_colimit_post_of_comp F (H.rightDerived p) G this

end

/-- A scheme `T` with an étale morphism to an object `U` of the site of algebraic spaces étale over
`X`, as an object of this site. -/
private def spacesEtaleOfChart {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS} {U : SpacesEtale B S hS X} {T : BigFppfOver B S hS}
    (g : yoneda.obj T ⟶ U.obj.left.obj) (hg : IsEtale B S hS g) : SpacesEtale B S hS X :=
  ⟨Over.mk (ObjectProperty.homMk (g ≫ U.obj.hom.hom) :
    (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ X),
    isEtale_comp B S hS hg U.property⟩

/-- Every algebraic space étale over `X` has a covering by quasi-compact and quasi-separated ones.
-/
private lemma exists_quasiCompact_quasiSeparated_cover
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    (U : SpacesEtale B S hS X) :
    ∃ E : PreZeroHypercover.{u + 1} U,
      SpacesEtale.IsCovering B S hS X ⟨U, E⟩ ∧
      ∀ i, IsQuasiCompactSpace B S hS (E.X i).obj.left.obj ∧
        IsAbsolutelyQuasiSeparated B S hS (E.X i).obj.left.obj := by
  obtain ⟨I, V, hV, hdata⟩ := exists_zariski_cover_affine_etale_atlas
    B S hS U.obj.left.obj U.obj.left.property
  choose T f W hAff hSurj hEt hW hbase using hdata
  let g (i : I) := f i ≫ (V i).ι
  have hg (i : I) : IsEtale B S hS (g i) :=
    isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS (hEt i))
      (isEtale_of_isOpenImmersion B S hS (hV.1 i).2)
  let E : PreZeroHypercover.{u + 1} U :=
    ⟨ULift.{u + 1} I, fun i ↦ spacesEtaleOfChart (g i.down) (hg i.down),
      fun i ↦ ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk (g i.down)) rfl)⟩
  refine ⟨E, ?_, ?_⟩
  · intro x
    have hx : x ∈ ⋃ i, Set.range (pointsMap B S hS (V i).toFunctor (V i).ι) := by
      rw [(isZariskiCover_iff_iUnion_points
        B S hS U.obj.left.obj U.obj.left.property I V hV.1).mp hV]
      trivial
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hz⟩ := (presheafSurjective_iff_isSurjective_yoneda
      B S hS (V i).toFunctor (hV.1 i).1 (T i) (f i)).mp (hSurj i) y
    refine ⟨⟨i⟩, z, ?_⟩
    change pointsMap B S hS (yoneda.obj (T i)) (f i ≫ (V i).ι) z = x
    rw [pointsMap_comp, Function.comp_apply, hz]
    exact hy
  · rintro ⟨i⟩
    change IsQuasiCompactSpace B S hS (yoneda.obj (T i)) ∧
      IsAbsolutelyQuasiSeparated B S hS (yoneda.obj (T i))
    have := hAff i
    exact ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS (T i) (hAff i),
      isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _
        ⟨T i, inferInstance, ⟨Functor.RepresentableBy.yoneda (T i)⟩⟩⟩

/-- Every covering sieve of the site of algebraic spaces étale over `X` contains a covering family.
-/
private lemma spacesEtale_exists_covering_refining_sieve
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    {U : SpacesEtale B S hS X} {R : Sieve U}
    (hR : R ∈ SpacesEtale.topology B S hS X U) :
    ∃ E : PreZeroHypercover.{u + 1} U,
      SpacesEtale.IsCovering B S hS X ⟨U, E⟩ ∧ E.presieve₀ ≤ R := by
  classical
  rw [SpacesEtale.topology, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of U P hP =>
      obtain ⟨E, hEq, hE⟩ := hP
      exact ⟨E, hE, by rw [hEq]; exact Sieve.le_generate _⟩
  | top U =>
      exact ⟨PreZeroHypercover.singleton (𝟙 U),
        (SpacesEtale.isSite B S hS X).1 (𝟙 U), fun _ _ _ ↦ trivial⟩
  | pullback U R hR V f ih =>
      obtain ⟨E, hE, hle⟩ := ih
      obtain ⟨P, p₁, p₂, hpb, hP⟩ :=
        (SpacesEtale.isSite B S hS X).2.2 ⟨U, E⟩ hE V f
      let F : PreZeroHypercover.{u + 1} V := ⟨E.I₀, P, p₂⟩
      refine ⟨F, hP, ?_⟩
      rw [Presieve.ofArrows_le_iff]
      intro i
      rw [Sieve.pullback_apply, ← (hpb i).w]
      exact R.downward_closed (hle _ _ ⟨i⟩) (p₁ i)
  | transitive U R Q hR hRQ ihR ihRQ =>
      obtain ⟨E, hE, hle⟩ := ihR
      have hlocal (i : E.I₀) := ihRQ (hle _ _ ⟨i⟩)
      choose F hF hFle using hlocal
      have hEF : SpacesEtale.IsCovering B S hS X ⟨U, E.bind F⟩ :=
        (SpacesEtale.isSite B S hS X).2.1 ⟨U, E⟩ hE
          (fun i ↦ ⟨E.X i, F i⟩) hF (fun _ ↦ rfl)
      refine ⟨E.bind F, hEF, ?_⟩
      rw [Presieve.ofArrows_le_iff]
      rintro ⟨i, j⟩
      exact hFle i _ _ ⟨j⟩

/-- A covering family of a quasi-compact algebraic space étale over `X` has a finite subfamily that
covers. -/
private lemma exists_finite_subcover
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    {U : SpacesEtale B S hS X}
    (hU : IsQuasiCompactSpace B S hS U.obj.left.obj)
    (E : PreZeroHypercover.{u + 1} U)
    (hE : SpacesEtale.IsCovering B S hS X ⟨U, E⟩) :
    ∃ t : Finset E.I₀,
      SpacesEtale.IsCovering B S hS X
        ⟨U, ⟨(t : Set E.I₀), fun i ↦ E.X i.1, fun i ↦ E.f i.1⟩⟩ := by
  classical
  have : CompactSpace (points B S hS U.obj.left.obj) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS U.obj.left.obj
      U.obj.left.property).mp hU
  let V (i : E.I₀) : Set (points B S hS U.obj.left.obj) :=
    Set.range (pointsMap B S hS (E.X i).obj.left.obj (E.f i).hom.left.hom)
  have hV (i : E.I₀) : IsOpen (V i) :=
    (isOpenMap_pointsMap_of_isEtale B S hS (E.f i).hom.left.hom
      (E.X i).obj.left.property U.obj.left.property
      (isEtale_of_isEtale_over B S hS
        (E.X i).obj.left.property U.obj.left.property X.property
        (E.f i).hom.left.hom (E.X i).obj.hom.hom U.obj.hom.hom
        (E.X i).property U.property
        (congrArg (fun f ↦ f.hom) (E.f i).hom.w))).isOpen_range
  have hcover : Set.univ ⊆ ⋃ i, V i := fun x _ ↦ Set.mem_iUnion.mpr (hE x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  refine ⟨t, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hit, y, hy⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i, hit⟩, y, hy⟩

/-- Every covering sieve of a quasi-compact algebraic space étale over `X` contains a finite
covering family of quasi-compact and quasi-separated ones. -/
private lemma exists_finite_quasiCompact_quasiSeparated_refinement
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    {U : SpacesEtale B S hS X}
    (hU : IsQuasiCompactSpace B S hS U.obj.left.obj)
    (R : Sieve U) (hR : R ∈ SpacesEtale.topology B S hS X U) :
    ∃ E : PreZeroHypercover.{u + 1} U,
      E.sieve₀ ∈ SpacesEtale.topology B S hS X U ∧
      Finite E.I₀ ∧
      (∀ i, IsQuasiCompactSpace B S hS (E.X i).obj.left.obj ∧
        IsAbsolutelyQuasiSeparated B S hS (E.X i).obj.left.obj) ∧ E.sieve₀ ≤ R := by
  classical
  obtain ⟨E, hE, hle⟩ := spacesEtale_exists_covering_refining_sieve B S hS X hR
  choose F hF hqcqs using fun i ↦
    exists_quasiCompact_quasiSeparated_cover B S hS X (E.X i)
  have hEF : SpacesEtale.IsCovering B S hS X ⟨U, E.bind F⟩ :=
    (SpacesEtale.isSite B S hS X).2.1 ⟨U, E⟩ hE
      (fun i ↦ ⟨E.X i, F i⟩) hF (fun _ ↦ rfl)
  obtain ⟨t, ht⟩ := exists_finite_subcover B S hS X hU (E.bind F) hEF
  let H : PreZeroHypercover.{u + 1} U :=
    ⟨(t : Set (E.bind F).I₀), fun i ↦ (E.bind F).X i.1, fun i ↦ (E.bind F).f i.1⟩
  refine ⟨H, ?_, inferInstance, ?_, ?_⟩
  · exact (SpacesEtale.precoverage B S hS X).le_toPrecoverage_toGrothendieck
      _ ⟨H, rfl, ht⟩
  · rintro ⟨⟨i, j⟩, hij⟩
    exact hqcqs i j
  · change Sieve.generate H.presieve₀ ≤ R
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    rintro ⟨⟨i, j⟩, hij⟩
    exact R.downward_closed (hle _ _ ⟨i⟩) ((F i).f j)

/-- Two morphisms of the site of algebraic spaces étale over `X` are equal if they are equal as
morphisms of presheaves. -/
private lemma spacesEtale_hom_ext
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS}
    {U V : SpacesEtale B S hS X} {f g : U ⟶ V}
    (h : f.hom.left.hom = g.hom.left.hom) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ObjectProperty.hom_ext _ h))

/-- Let `U` and `V` be quasi-compact and quasi-separated, and `W` quasi-separated, in the site of
algebraic spaces étale over `X`. Then `U ×_W V` is quasi-compact and quasi-separated. -/
private lemma exists_quasiCompact_quasiSeparated_pullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    {U V W : SpacesEtale B S hS X} (f : U ⟶ W) (g : V ⟶ W)
    (hUqc : IsQuasiCompactSpace B S hS U.obj.left.obj)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS U.obj.left.obj)
    (hVqc : IsQuasiCompactSpace B S hS V.obj.left.obj)
    (hVqs : IsAbsolutelyQuasiSeparated B S hS V.obj.left.obj)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.obj.left.obj) :
    ∃ t : PullbackCone f g, Nonempty (IsLimit t) ∧
      IsQuasiCompactSpace B S hS t.pt.obj.left.obj ∧
      IsAbsolutelyQuasiSeparated B S hS t.pt.obj.left.obj := by
  classical
  let P := AlgebraicSpaces.fiberProduct B S hS f.hom.left g.hom.left
  let a : P ⟶ U.obj.left := ObjectProperty.homMk (pullback.fst f.hom.left.hom g.hom.left.hom)
  let b : P ⟶ V.obj.left := ObjectProperty.homMk (pullback.snd f.hom.left.hom g.hom.left.hom)
  have hab : IsPullback a b f.hom.left g.hom.left :=
    AlgebraicSpaces.isPullback_fiberProduct B S hS f.hom.left g.hom.left
  have hg : IsEtale B S hS g.hom.left.hom :=
    isEtale_of_isEtale_over B S hS V.obj.left.property W.obj.left.property
      X.property g.hom.left.hom V.obj.hom.hom W.obj.hom.hom V.property W.property
      (congrArg (fun f ↦ f.hom) g.hom.w)
  have ha : IsEtale B S hS a.hom :=
    isEtale_of_isPullback B S hS b a g.hom.left f.hom.left hab.flip hg
  let Q : SpacesEtale B S hS X :=
    ⟨Over.mk (a ≫ U.obj.hom), by
      intro A φ hφ
      simpa [Category.assoc] using U.property A (φ ≫ a.hom) (ha A φ hφ)⟩
  let a' : Q ⟶ U := ObjectProperty.homMk (Over.homMk a rfl)
  let b' : Q ⟶ V := ObjectProperty.homMk (Over.homMk b (by
    change b ≫ V.obj.hom = a ≫ U.obj.hom
    rw [← g.hom.w, ← f.hom.w, ← Category.assoc, ← Category.assoc, hab.w]))
  have h : IsPullback a' b' f g :=
    IsPullback.of_map (SpacesEtale.inclusion B S hS X ⋙ Over.forget X)
      (spacesEtale_hom_ext pullback.condition) hab
  refine ⟨h.cone, ⟨h.isLimit⟩, ?_, ?_⟩
  · exact isQuasiCompactSpace_pullback B S hS f.hom.left.hom g.hom.left.hom
      U.obj.left.property W.obj.left.property hUqc hVqc hWqs
  · exact isAbsolutelyQuasiSeparated_pullback B S hS f.hom.left.hom g.hom.left.hom
      U.obj.left.property V.obj.left.property W.obj.left.property hUqs hVqs

/-- Abelian sheaves on the site of algebraic spaces étale over `X` have enough injectives. -/
private noncomputable local instance spacesSheaf_enoughInjectives
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) :
    EnoughInjectives (Sheaf (SpacesEtale.topology B S hS X) Ab.{u + 1}) :=
  IsGrothendieckAbelian.enoughInjectives

/-- The functor of sections over an object of the site of algebraic spaces étale over `X` is
additive. -/
private noncomputable local instance spacesSections_additive
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (U : SpacesEtale B S hS X) :
    ((sheafSections (SpacesEtale.topology B S hS X) Ab.{u + 1}).obj
      (Opposite.op U)).Additive where
  map_add := rfl

/-- Let `U` be quasi-compact and quasi-separated in the site of algebraic spaces étale over `X`.
Then `H^p(U, -)` commutes with filtered colimits. -/
private lemma isIso_colimit_post_rightDerived_spacesSections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    (U : SpacesEtale B S hS X)
    (hUqc : IsQuasiCompactSpace B S hS U.obj.left.obj)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS U.obj.left.obj)
    (p : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u + 1}]
    (F : I ⥤ Sheaf (SpacesEtale.topology B S hS X) Ab.{u + 1}) :
    IsIso (colimit.post F
      (((sheafSections (SpacesEtale.topology B S hS X) Ab.{u + 1}).obj
        (Opposite.op U)).rightDerived p)) := by
  let Q : Set (SpacesEtale B S hS X) := fun V ↦
    IsQuasiCompactSpace B S hS V.obj.left.obj ∧
      IsAbsolutelyQuasiSeparated B S hS V.obj.left.obj
  let Cov : ∀ V : SpacesEtale B S hS X, Set (PreZeroHypercover.{u + 1} V) :=
    fun V E ↦ E.sieve₀ ∈ SpacesEtale.topology B S hS X V ∧
      Q V ∧ Finite E.I₀ ∧ ∀ i, Q (E.X i)
  apply isIso_colimit_post_rightDerived_sheafSections_anySize
    (SpacesEtale.topology B S hS X) Q Cov
    (fun _ _ h ↦ h.1) ?_ ?_ p U ⟨hUqc, hUqs⟩ F
  · intro V E hE
    exact ⟨hE.2.2.1, hE.2.1, hE.2.2.2, fun n a ↦
      DCAG.Cohomology.exists_widePullback_in Q
        (fun f g hV hW hT ↦ exists_quasiCompact_quasiSeparated_pullback B S hS X f g
          hV.1 hV.2 hW.1 hW.2 hT.2) hE.2.1 (n + 1)
        (fun i ↦ E.X (a i)) (fun i ↦ E.f (a i)) (fun i ↦ hE.2.2.2 (a i))⟩
  · intro V hV R hR
    obtain ⟨E, hE, hfin, hqcqs, hle⟩ :=
      exists_finite_quasiCompact_quasiSeparated_refinement B S hS X hV.1 R hR
    exact ⟨E, ⟨hE, hV, hfin, hqcqs⟩, hle⟩

/-- The functor of global sections on the site of algebraic spaces étale over `X` is additive. -/
private noncomputable local instance spacesGlobalSections_additive
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) :
    (Sheaf.Γ (SpacesEtale.topology B S hS X) Ab.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Let `X` be quasi-compact and quasi-separated. The cohomology on the site of algebraic spaces
étale over `X` commutes with filtered colimits. -/
private lemma isIso_colimit_post_rightDerived_spacesGlobalSections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.obj)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.obj)
    (p : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u + 1}]
    (F : I ⥤ Sheaf (SpacesEtale.topology B S hS X) Ab.{u + 1}) :
    IsIso (colimit.post F
      ((Sheaf.Γ (SpacesEtale.topology B S hS X) Ab.{u + 1}).rightDerived p)) := by
  have := isIso_colimit_post_rightDerived_spacesSections B S hS X
    (SpacesEtale.final B S hS X) hqc hqs p F
  exact CategoryTheory.Limits.isIso_colimit_post_of_natIso F
    (DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
      (Sheaf.ΓNatIsoSheafSections (SpacesEtale.topology B S hS X)
        Ab.{u + 1} (SpacesEtale.isTerminalFinal B S hS X)) p)

/-- Abelian sheaves with values one universe up on the small étale site of `X` have a functor of
global sections: it is the right adjoint of the constant sheaf functor. -/
instance hasGlobalSectionsFunctor_smallEtale_succ (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    HasGlobalSectionsFunctor (SmallEtale.topology B S hS X) Ab.{u + 1} :=
  have : HasLimitsOfSize.{u, u + 1} Ab.{u + 1} := inferInstance
  have : HasLimitsOfShape (SmallEtale B S hS X)ᵒᵖ Ab.{u + 1} :=
    HasLimitsOfSize.has_limits_of_shape _
  hasGlobalSectionsFunctor_of_hasLimitsOfShape _ _

/-- Let `X` be a quasi-compact and quasi-separated algebraic space and `F` a filtered diagram of
abelian sheaves on the small étale site of `X`. The morphism `colim H^p(X, F_i) ⟶ H^p(X, colim F_i)`
is an isomorphism. -/
@[stacks 073E, sga "4 VII 3.3"]
theorem isIso_colimit_post_rightDerived_globalSections
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (p : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u + 1}]
    (F : I ⥤ Sheaf (SmallEtale.topology B S hS X) Ab.{u + 1}) :
    IsIso (colimit.post F
      ((Sheaf.Γ (SmallEtale.topology B S hS X) Ab.{u + 1}).rightDerived p)) := by
  let Xalg : AlgebraicSpaces B S hS := ⟨X, hX⟩
  have : (comparisonFunctor B S hS Xalg).IsContinuous (SmallEtale.topology B S hS X)
      (SpacesEtale.topology B S hS Xalg) := comparisonFunctor_isContinuous B S hS Xalg
  have : (comparisonFunctor B S hS Xalg).IsDenseSubsite (SmallEtale.topology B S hS X)
      (SpacesEtale.topology B S hS Xalg) := comparisonFunctor_isDenseSubsite B S hS Xalg
  have : (Sheaf.Γ (SmallEtale.topology B S hS X) Ab.{u + 1}).Additive :=
    smallEtaleGamma_additive B S hS X
  have : HasLimitsOfSize.{u, u + 1} Ab.{u + 1} := inferInstance
  have (Y : (SpacesEtale B S hS Xalg)ᵒᵖ) :
      HasLimitsOfShape (StructuredArrow Y (comparisonFunctor B S hS Xalg).op) Ab.{u + 1} :=
    HasLimitsOfSize.has_limits_of_shape _
  open DCAG.Cohomology.ColimitsOfCohomology in
  exact isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite
    (SmallEtale.topology B S hS X) (SpacesEtale.topology B S hS Xalg)
    (comparisonFunctor B S hS Xalg) Ab.{u + 1} p F
    (isIso_colimit_post_rightDerived_spacesGlobalSections B S hS Xalg hqc hqs p _)

end AlgebraicGeometry.Space

end
