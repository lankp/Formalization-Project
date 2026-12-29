/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/RestrictionToAlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.Stacks.FlatFppfRinged
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
import Preliminaries.SitesAndSheaves.Cocontinuous.LowerShriekTypeExactness
import Preliminaries.SitesAndSheaves.Continuous

/-!
# Restriction to the small étale site of an algebraic space

Let `𝒳 ⥤ (Sch/S)_{fppf}` be a category fibred in groupoids representable by an algebraic space
`F`, and fix an equivalence over the site between `𝒳` and the category of elements of the sheaf
of points of `F`. An étale chart `φ : U ⟶ F` is an element of that sheaf over `U`, so the
equivalence turns it into an object of `𝒳` over `U`; this is a functor `F_étale ⥤ 𝒳` which is
continuous and cocontinuous for the étale topology on `𝒳`.

## Main definitions

* `CategoryTheory.PresheafOfCategories.costructuredArrowToElements`: the scheme charts of a
  presheaf of sets are its category of elements.
* `AlgebraicGeometry.Space.restrictionFunctor`: the functor `F_étale ⥤ 𝒳` induced by a chosen
  equivalence.
* `AlgebraicGeometry.Space.schemeChartFunctor`: its extension to all scheme charts of `F`.
* `AlgebraicGeometry.Space.restrictionToposHom` and
  `AlgebraicGeometry.Space.restrictionRingedToposHom`: the morphism of topoi, and of ringed topoi,
  `i_F : Sh(F_étale) ⟶ Sh(𝒳_étale)`.
* `AlgebraicGeometry.Space.restrictionSheafFunctor`: the restriction `ℱ ↦ ℱ|_{F_étale}`.
* `AlgebraicGeometry.Space.lowerShriek`: the inverse image `π_F^{-1} = i_{F,!}`, and
  `AlgebraicGeometry.Space.lowerShriekAdjunction`: `i_{F,!} ⊣ i_F^{-1}`.

## Main results

* `AlgebraicGeometry.Space.restrictionFunctor_coversTop` and
  `AlgebraicGeometry.Space.exists_restrictionFunctor_coversTop_singleton`: the objects coming
  from étale charts, and already a single one of them, cover the final object of the inherited
  étale site of `𝒳`.
* `AlgebraicGeometry.Space.lowerShriek_preservesFiniteLimits` and
  `AlgebraicGeometry.Space.lowerShriek_preservesFiniteColimits`: `i_{F,!}` is exact on sheaves
  of sets, so `AlgebraicGeometry.Space.restrictionFunctor_isMorphismOfSites` holds.

## References

* [Stacks Project, Tag 073M](https://stacks.math.columbia.edu/tag/073M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace CategoryTheory.PresheafOfCategories

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] (G : Cᵒᵖ ⥤ Type v₁)

/-- A scheme chart `φ : yoneda.obj U ⟶ G` of a presheaf of sets, read as an element of `G` over
`U`: the two categories have the same objects and the same morphisms, the factorizations. -/
def costructuredArrowToElements :
    CostructuredArrow yoneda G ⥤ (presheafOfCategories (G ⋙ typeToCat)).obj where
  obj X := ⟨X.left, Discrete.mk (yonedaEquiv X.hom)⟩
  map {X Y} f := ⟨f.left, Discrete.eqToHom (by
    calc yonedaEquiv X.hom = yonedaEquiv (yoneda.map f.left ≫ Y.hom) :=
          congrArg yonedaEquiv f.w.symm
      _ = G.map f.left.op (yonedaEquiv Y.hom) := (yonedaEquiv_naturality Y.hom f.left).symm)⟩
  map_id _ := elements_hom_ext _ _ rfl
  map_comp _ _ := elements_hom_ext _ _ rfl

/-- The base of the element attached to a scheme chart `X` is `X.left`. -/
@[simp] theorem costructuredArrowToElements_obj_base (X : CostructuredArrow yoneda G) :
    ((costructuredArrowToElements G).obj X).base = X.left := rfl

/-- The element of `G` attached to a scheme chart `X` is `yonedaEquiv X.hom`. -/
@[simp] theorem costructuredArrowToElements_obj_fiber_as (X : CostructuredArrow yoneda G) :
    ((costructuredArrowToElements G).obj X).fiber.as = yonedaEquiv X.hom := rfl

/-- The comparison of the scheme charts of `G` with its category of elements is strictly over
the base category. -/
theorem costructuredArrowToElements_comp :
    costructuredArrowToElements G ⋙ (presheafOfCategories (G ⋙ typeToCat)).p =
      CostructuredArrow.proj yoneda G := rfl

/-- The comparison of the scheme charts of `G` with its category of elements is full. -/
instance costructuredArrowToElements_full : (costructuredArrowToElements G).Full where
  map_surjective {X Y} f := by
    refine ⟨CostructuredArrow.homMk f.base (yonedaEquiv.injective ?_), ?_⟩
    · exact (yonedaEquiv_naturality Y.hom f.base).symm.trans
        (Discrete.eq_of_hom f.fiber).symm
    · exact elements_hom_ext _ _ rfl

/-- The comparison of the scheme charts of `G` with its category of elements is faithful. -/
instance costructuredArrowToElements_faithful : (costructuredArrowToElements G).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (congrArg (fun t => t.base) h)

/-- The comparison of the scheme charts of `G` with its category of elements is essentially
surjective. -/
instance costructuredArrowToElements_essSurj : (costructuredArrowToElements G).EssSurj where
  mem_essImage X :=
    ⟨CostructuredArrow.mk (yonedaEquiv.symm X.fiber.as),
      ⟨elementsIsoOfBaseIso (Iso.refl X.base) (by simp; rfl)⟩⟩

/-- The scheme charts of `G` are equivalent to its category of elements. -/
instance costructuredArrowToElements_isEquivalence :
    (costructuredArrowToElements G).IsEquivalence where

end CategoryTheory.PresheafOfCategories

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  {𝒳 : Type v} [Category.{w} 𝒳] (p : 𝒳 ⥤ BigFppfOver B S hS)

/-- The functor `F_étale ⥤ 𝒳` attached to an equivalence over the site between a category
fibred in groupoids `𝒳` and the category of elements of the sheaf of points of `F`: an étale
chart of `F` is an element of that sheaf, hence an object of `𝒳`. -/
noncomputable def restrictionFunctor
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    SmallEtale B S hS F ⥤ 𝒳 :=
  SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor

/-- The functor `F_étale ⥤ 𝒳` is full. -/
instance restrictionFunctor_full
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (restrictionFunctor B S hS F p e).Full :=
  letI : e.inv.functor.Full := inferInstanceAs e.toEquivalence.inverse.Full
  inferInstanceAs (SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor).Full

/-- The functor `F_étale ⥤ 𝒳` is faithful. -/
instance restrictionFunctor_faithful
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (restrictionFunctor B S hS F p e).Faithful :=
  letI : e.inv.functor.Faithful := inferInstanceAs e.toEquivalence.inverse.Faithful
  inferInstanceAs (SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor).Faithful

/-- The functor `F_étale ⥤ 𝒳` preserves pullbacks. -/
instance restrictionFunctor_preservesPullbacks
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    PreservesLimitsOfShape WalkingCospan (restrictionFunctor B S hS F p e) :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (SmallEtale.inclusion B S hS F ⋙
      PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor))

/-! ### Smallness of the representing category -/

/-- The scheme charts of `F`, read as objects of `𝒳`: the functor `F_étale ⥤ 𝒳` of the source
extends to all scheme charts, not only the étale ones. -/
noncomputable def schemeChartFunctor
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    CostructuredArrow yoneda F ⥤ 𝒳 :=
  PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor

/-- A scheme chart of `F` is sent to an object of `𝒳` over its underlying scheme. -/
theorem schemeChartFunctor_comp
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    schemeChartFunctor B S hS F p e ⋙ p = CostructuredArrow.proj yoneda F := by
  rw [schemeChartFunctor, Functor.assoc, e.inv.w,
    PresheafOfCategories.costructuredArrowToElements_comp]

/-- The scheme charts of `F` are equivalent to `𝒳`. -/
instance schemeChartFunctor_isEquivalence
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (schemeChartFunctor B S hS F p e).IsEquivalence :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PresheafOfCategories.costructuredArrowToElements F ⋙
    e.inv.functor).IsEquivalence

/-! ### Products of charts -/

/-- The fibre product of two étale charts of `F` is already their product among all scheme
charts: the representing base change has the required universal property against an arbitrary
chart, not merely against an étale one. -/
private noncomputable def chartProdIsLimit (X Y : SmallEtale B S hS F) :
    Limits.IsLimit (Limits.BinaryFan.mk (SmallEtale.prodFst B S hS F X Y).hom
      (SmallEtale.prodSnd B S hS F X Y).hom) := by
  refine Limits.BinaryFan.isLimitMk (fun s => CostructuredArrow.homMk
    (X.property.rep.lift' (s.fst : s.pt ⟶ X.obj).left (s.snd : s.pt ⟶ Y.obj).left
      ((CostructuredArrow.w (s.fst : s.pt ⟶ X.obj)).trans
        (CostructuredArrow.w (s.snd : s.pt ⟶ Y.obj)).symm)) ?_) ?_ ?_ ?_
  · change yoneda.map _ ≫ yoneda.map (X.property.rep.snd Y.obj.hom) ≫ Y.obj.hom = _
    rw [← Functor.map_comp_assoc, Functor.relativelyRepresentable.lift'_snd]
    exact CostructuredArrow.w (s.snd : s.pt ⟶ Y.obj)
  · intro s
    exact CostructuredArrow.hom_ext _ _ (Functor.relativelyRepresentable.lift'_fst _ _ _ _)
  · intro s
    exact CostructuredArrow.hom_ext _ _ (Functor.relativelyRepresentable.lift'_snd _ _ _ _)
  · intro s m h₁ h₂
    have e₁ : m.left ≫ X.property.rep.fst' Y.obj.hom = (s.fst : s.pt ⟶ X.obj).left :=
      congrArg (fun f : s.pt ⟶ X.obj => f.left) h₁
    have e₂ : m.left ≫ X.property.rep.snd Y.obj.hom = (s.snd : s.pt ⟶ Y.obj).left :=
      congrArg (fun f : s.pt ⟶ Y.obj => f.left) h₂
    refine CostructuredArrow.hom_ext _ _ (Functor.relativelyRepresentable.hom_ext' _ ?_ ?_)
    · exact e₁.trans (Functor.relativelyRepresentable.lift'_fst _ _ _ _).symm
    · exact e₂.trans (Functor.relativelyRepresentable.lift'_snd _ _ _ _).symm

/-- The inclusion of the étale charts into all scheme charts of `F` preserves binary products,
both being the fibre product over `F`. -/
noncomputable instance smallEtaleInclusion_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair) (SmallEtale.inclusion B S hS F) := by
  have h (X Y : SmallEtale B S hS F) :
      PreservesLimit (Limits.pair X Y) (SmallEtale.inclusion B S hS F) :=
    Limits.preservesLimit_of_preserves_limit_cone (SmallEtale.prodIsLimit B S hS F X Y)
      ((Limits.isLimitMapConeBinaryFanEquiv _ _ _).symm (chartProdIsLimit B S hS F X Y))
  exact ⟨fun {K} => Limits.preservesLimit_of_iso_diagram _ (Limits.diagramIsoPair K).symm⟩

/-- The functor `F_étale ⥤ 𝒳` preserves binary products, which in the small étale site of `F`
are the fibre products over `F`. -/
noncomputable instance
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    PreservesLimitsOfShape (Discrete WalkingPair) (restrictionFunctor B S hS F p e) :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PreservesLimitsOfShape (Discrete WalkingPair)
    (SmallEtale.inclusion B S hS F ⋙
      PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor))

/-! ### The charts cover the final object -/

/-- A single surjective étale morphism of the big fppf category of `S` generates an étale
covering sieve of its target. -/
private theorem singleton_etale_mem {V W : B.Schemes} (f : V ⟶ W)
    [Etale (B.inclusion.map f)] [Surjective (B.inclusion.map f)] :
    Sieve.generate (Presieve.singleton f) ∈ B.etaleTopology W := by
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨PreZeroHypercover.singleton f, (PreZeroHypercover.presieve₀_singleton f).symm, ?_⟩
  constructor
  · constructor
    · change (PreZeroHypercover.singleton f).presieve₀.map B.inclusion ∈
        Scheme.fppfPrecoverage _
      rw [PreZeroHypercover.presieve₀_singleton, Presieve.map_singleton]
      exact Scheme.Hom.singleton_mem_fppfPrecoverage _
    · exact ((B.isSite).1 (𝟙 W)).2
  · change ((PreZeroHypercover.singleton f).map B.inclusion).presieve₀ ∈
      Scheme.etalePrecoverage _
    rw [PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀_singleton,
      Presieve.map_singleton]
    exact (Scheme.singleton_mem_precoverage_iff _ _).mpr ⟨Surjective.surj, inferInstance⟩

/-- A morphism of `𝒳` whose image generates an étale covering sieve generates a covering sieve
of the inherited étale topology, its members being strongly cartesian. -/
private theorem singleton_inherited_etale_mem (hp : p.IsFiberedInGroupoids) {V W : 𝒳} (f : V ⟶ W)
    (hf : Sieve.generate (Presieve.singleton (p.map f)) ∈
      (BigFppfOver.baseOverTopology B S hS .etale) (p.obj W)) :
    Sieve.generate (Presieve.singleton f) ∈
      BigFppfOver.associatedTopology B S hS p .etale W := by
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨fun _ g _ => hp.isStronglyCartesian g, ?_⟩
  rw [GrothendieckTopology.mem_toPrecoverage_iff, Presieve.map_singleton]
  exact hf

/-- **Stacks 073M, by a single chart.** One object of `𝒳` already covers the final object of the
inherited étale site of `𝒳`: the object coming from an étale chart `A` of `F` built on a scheme
atlas of the algebraic space.

The surjective étale chart `φ : U ⟶ F` of the algebraic space does not depend on the object being
covered, so neither does the chart `A = (U ⟶ F)` it produces: for an object of `𝒳`, which is up
to isomorphism a scheme chart `V ⟶ F`, the base change `V ×_F U ⟶ V` of `φ` is a surjective
étale morphism, hence a one-element covering of that object, and it factors through `A` by its
other projection `V ×_F U ⟶ U`. So the single-object family `fun _ : Unit => A` suffices. -/
theorem exists_restrictionFunctor_coversTop_singleton (hF : IsAlgebraicSpace B S hS F)
    (hp : p.IsFiberedInGroupoids)
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    ∃ A : SmallEtale B S hS F,
      (BigFppfOver.associatedTopology B S hS p .etale).CoversTop
        (fun _ : Unit => (restrictionFunctor B S hS F p e).obj A) := by
  obtain ⟨U, a, ha, he⟩ := hF.exists_atlas
  set A : SmallEtale B S hS F := ⟨CostructuredArrow.mk a, he⟩
  refine ⟨A, ?_⟩
  set H := schemeChartFunctor B S hS F p e
  set K := BigFppfOver.associatedTopology B S hS p .etale
  have hc (V : CostructuredArrow yoneda F) :
      Sieve.ofObjects (fun _ : Unit => (restrictionFunctor B S hS F p e).obj A) (H.obj V) ∈
        K (H.obj V) := by
    let r := he.rep
    let W := CostructuredArrow.mk (yoneda.map (r.snd V.hom) ≫ V.hom)
    let b : W ⟶ V := CostructuredArrow.homMk (r.snd V.hom)
    let c : W ⟶ A.obj := CostructuredArrow.homMk (r.fst' V.hom) (by
      simpa only [W, A, CostructuredArrow.mk, Functor.relativelyRepresentable.map_fst'] using
        r.w V.hom)
    apply K.superset_covering ((Sieve.generate_le_iff _ _).mpr ?_)
      (singleton_inherited_etale_mem B S hS p hp (H.map b) ?_)
    · rintro _ _ ⟨⟩
      exact ⟨(), ⟨H.map c⟩⟩
    · have hb : Sieve.generate (Presieve.singleton b.left) ∈
          (BigFppfOver.baseOverTopology B S hS .etale) V.left := by
        rw [GrothendieckTopology.mem_over_iff]
        change (Sieve.generate (Presieve.singleton b.left)).functorPushforward
          (Over.forget (B.obj hS)) ∈ _
        rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton]
        let : Etale (B.inclusion.map b.left.left) := he.property_snd V.hom
        let : Surjective (B.inclusion.map b.left.left) :=
          ha.property V.hom (r.fst V.hom) (r.snd V.hom) (r.isPullback V.hom)
        exact singleton_etale_mem B b.left.left
      exact (congrArg (fun Q : CostructuredArrow yoneda F ⥤ BigFppfOver B S hS =>
        Sieve.generate (Presieve.singleton (Q.map b)) ∈
          (BigFppfOver.baseOverTopology B S hS .etale) (Q.obj V))
        (schemeChartFunctor_comp B S hS F p e)).mpr hb
  exact fun X => K.superset_covering (fun _ _ hf => hf)
    (K.pullback_stable (H.objObjPreimageIso X).inv (hc (H.objPreimage X)))

/-- **Stacks 073M.** The objects of `𝒳` coming from étale charts of `F` cover the final object
of the inherited étale site of `𝒳`.

This is where the surjective étale chart `φ : U ⟶ F` of the algebraic space enters: an object of
`𝒳` is, up to isomorphism, a scheme chart `V ⟶ F`, and the base change `V ×_F U ⟶ V` of `φ` is a
surjective étale morphism from an étale chart, hence a one-element covering of that object. -/
theorem restrictionFunctor_coversTop (hF : IsAlgebraicSpace B S hS F)
    (hp : p.IsFiberedInGroupoids)
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (BigFppfOver.associatedTopology B S hS p .etale).CoversTop
      (restrictionFunctor B S hS F p e).obj := by
  obtain ⟨A, hA⟩ := exists_restrictionFunctor_coversTop_singleton B S hS F p hF hp e
  intro X
  refine (BigFppfOver.associatedTopology B S hS p .etale).superset_covering ?_ (hA X)
  rintro T g ⟨_, ⟨b⟩⟩
  exact ⟨A, ⟨b⟩⟩

end AlgebraicGeometry.Space

end
