/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/RestrictionToAlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
import Preliminaries.SitesAndSheaves.Cocontinuous.LowerShriekTypeExactness
import Preliminaries.SitesAndSheaves.Continuous
import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion

/-!
# Restriction to the small étale site of an algebraic space

Let $𝒳$ be a category fibred in groupoids over the big fppf site of a scheme $S$ that is equivalent
to the category of elements of an algebraic space $F$. An étale chart $U → F$ is an element of $F$
over $U$, hence an object of $𝒳$. This gives a functor from the small étale site of $F$ to $𝒳$. It
is fully faithful, preserves binary products and pullbacks, and the objects in its image cover the
final object of $𝒳$ for the étale topology.

## Main definitions

* `CategoryTheory.PresheafOfCategories.costructuredArrowToElements`: the equivalence of the category
  of morphisms from representable presheaves to $G$ with the category of elements of $G$.
* `AlgebraicGeometry.Space.restrictionFunctor`: the functor from the small étale site of $F$ to $𝒳$.
* `AlgebraicGeometry.Space.schemeChartFunctor`: the equivalence of the category of all morphisms
  from schemes to $F$ with $𝒳$.

## Main results

* `AlgebraicGeometry.Space.exists_restrictionFunctor_coversTop_singleton`: one étale chart of $F$
  covers the final object of $𝒳$.
* `AlgebraicGeometry.Space.restrictionFunctor_coversTop`: the étale charts of $F$ cover the final
  object of $𝒳$.

## References

* [Stacks Project, Tag 073M](https://stacks.math.columbia.edu/tag/073M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.PresheafOfCategories

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] (G : Cᵒᵖ ⥤ Type v₁)

/-- The functor that sends a morphism $U → G$ from a representable presheaf to the element of $G(U)$
that it corresponds to. -/
def costructuredArrowToElements :
    CostructuredArrow yoneda G ⥤ (presheafOfCategories (G ⋙ typeToCat)).obj where
  obj X := ⟨X.left, Discrete.mk (yonedaEquiv X.hom)⟩
  map {X Y} f := ⟨f.left, Discrete.eqToHom (by
    calc yonedaEquiv X.hom = yonedaEquiv (yoneda.map f.left ≫ Y.hom) :=
          congrArg yonedaEquiv f.w.symm
      _ = G.map f.left.op (yonedaEquiv Y.hom) := (yonedaEquiv_naturality Y.hom f.left).symm)⟩
  map_id _ := elements_hom_ext _ _ rfl
  map_comp _ _ := elements_hom_ext _ _ rfl

/-- The element of a morphism $U → G$ lies over $U$. -/
@[simp] theorem costructuredArrowToElements_obj_base (X : CostructuredArrow yoneda G) :
    ((costructuredArrowToElements G).obj X).base = X.left := rfl

/-- The element of a morphism $a : U → G$ is the one that corresponds to $a$ by the Yoneda lemma. -/
@[simp] theorem costructuredArrowToElements_obj_fiber_as (X : CostructuredArrow yoneda G) :
    ((costructuredArrowToElements G).obj X).fiber.as = yonedaEquiv X.hom := rfl

/-- The functor from morphisms $U → G$ to elements of $G$ lies over the base category. -/
theorem costructuredArrowToElements_comp :
    costructuredArrowToElements G ⋙ (presheafOfCategories (G ⋙ typeToCat)).p =
      CostructuredArrow.proj yoneda G := rfl

/-- The functor from morphisms $U → G$ to elements of $G$ is full. -/
instance costructuredArrowToElements_full : (costructuredArrowToElements G).Full where
  map_surjective {X Y} f := by
    refine ⟨CostructuredArrow.homMk f.base (yonedaEquiv.injective ?_), ?_⟩
    · exact (yonedaEquiv_naturality Y.hom f.base).symm.trans
        (Discrete.eq_of_hom f.fiber).symm
    · exact elements_hom_ext _ _ rfl

/-- The functor from morphisms $U → G$ to elements of $G$ is faithful. -/
instance costructuredArrowToElements_faithful : (costructuredArrowToElements G).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (congrArg (fun t ↦ t.base) h)

/-- The functor from morphisms $U → G$ to elements of $G$ is essentially surjective. -/
instance costructuredArrowToElements_essSurj : (costructuredArrowToElements G).EssSurj where
  mem_essImage X :=
    ⟨CostructuredArrow.mk (yonedaEquiv.symm X.fiber.as),
      ⟨elementsIsoOfBaseIso (Iso.refl X.base) (by simp; rfl)⟩⟩

/-- The functor from morphisms $U → G$ to elements of $G$ is an equivalence. -/
instance costructuredArrowToElements_isEquivalence :
    (costructuredArrowToElements G).IsEquivalence where

end CategoryTheory.PresheafOfCategories

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  {𝒳 : Type v} [Category.{w} 𝒳] (p : 𝒳 ⥤ BigFppfOver B S hS)

/-- The functor from the small étale site of $F$ to $𝒳$ that belongs to an equivalence of $𝒳$ with
the category of elements of $F$ over the big fppf site. -/
noncomputable def restrictionFunctor
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    SmallEtale B S hS F ⥤ 𝒳 :=
  SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor

/-- The functor from the small étale site of $F$ to $𝒳$ is full. -/
instance restrictionFunctor_full
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (restrictionFunctor B S hS F p e).Full :=
  letI : e.inv.functor.Full := inferInstanceAs e.toEquivalence.inverse.Full
  inferInstanceAs (SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor).Full

/-- The functor from the small étale site of $F$ to $𝒳$ is faithful. -/
instance restrictionFunctor_faithful
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (restrictionFunctor B S hS F p e).Faithful :=
  letI : e.inv.functor.Faithful := inferInstanceAs e.toEquivalence.inverse.Faithful
  inferInstanceAs (SmallEtale.inclusion B S hS F ⋙
    PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor).Faithful

/-- The functor from the small étale site of $F$ to $𝒳$ preserves pullbacks. -/
instance restrictionFunctor_preservesPullbacks
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    PreservesLimitsOfShape WalkingCospan (restrictionFunctor B S hS F p e) :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (SmallEtale.inclusion B S hS F ⋙
      PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor))

/-! ### All morphisms from schemes -/

/-- The functor from the category of all morphisms $U → F$, with $U$ in the big fppf site, to $𝒳$.
-/
noncomputable def schemeChartFunctor
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    CostructuredArrow yoneda F ⥤ 𝒳 :=
  PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor

/-- The object of $𝒳$ that belongs to a morphism $U → F$ lies over $U$. -/
theorem schemeChartFunctor_comp
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    schemeChartFunctor B S hS F p e ⋙ p = CostructuredArrow.proj yoneda F := by
  rw [schemeChartFunctor, Functor.assoc, e.inv.w,
    PresheafOfCategories.costructuredArrowToElements_comp]

/-- The category of all morphisms $U → F$ is equivalent to $𝒳$. -/
instance schemeChartFunctor_isEquivalence
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    (schemeChartFunctor B S hS F p e).IsEquivalence :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PresheafOfCategories.costructuredArrowToElements F ⋙
    e.inv.functor).IsEquivalence

/-! ### Products of charts -/

/-- The product of two étale charts of $F$ is their product among all morphisms from schemes to $F$.
-/
private noncomputable def chartProdIsLimit (X Y : SmallEtale B S hS F) :
    Limits.IsLimit (Limits.BinaryFan.mk (SmallEtale.prodFst B S hS F X Y).hom
      (SmallEtale.prodSnd B S hS F X Y).hom) := by
  refine Limits.BinaryFan.isLimitMk (fun s ↦ CostructuredArrow.homMk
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
      congrArg (fun f : s.pt ⟶ X.obj ↦ f.left) h₁
    have e₂ : m.left ≫ X.property.rep.snd Y.obj.hom = (s.snd : s.pt ⟶ Y.obj).left :=
      congrArg (fun f : s.pt ⟶ Y.obj ↦ f.left) h₂
    refine CostructuredArrow.hom_ext _ _ (Functor.relativelyRepresentable.hom_ext' _ ?_ ?_)
    · exact e₁.trans (Functor.relativelyRepresentable.lift'_fst _ _ _ _).symm
    · exact e₂.trans (Functor.relativelyRepresentable.lift'_snd _ _ _ _).symm

/-- The inclusion of the étale charts into all morphisms from schemes to $F$ preserves binary
products. -/
noncomputable instance smallEtaleInclusion_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair) (SmallEtale.inclusion B S hS F) := by
  have h (X Y : SmallEtale B S hS F) :
      PreservesLimit (Limits.pair X Y) (SmallEtale.inclusion B S hS F) :=
    Limits.preservesLimit_of_preserves_limit_cone (SmallEtale.prodIsLimit B S hS F X Y)
      ((Limits.isLimitMapConeBinaryFanEquiv _ _ _).symm (chartProdIsLimit B S hS F X Y))
  exact ⟨fun {K} ↦ Limits.preservesLimit_of_iso_diagram _ (Limits.diagramIsoPair K).symm⟩

/-- The functor from the small étale site of $F$ to $𝒳$ preserves binary products. -/
noncomputable instance
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    PreservesLimitsOfShape (Discrete WalkingPair) (restrictionFunctor B S hS F p e) :=
  letI : e.inv.functor.IsEquivalence := inferInstanceAs e.toEquivalence.inverse.IsEquivalence
  inferInstanceAs (PreservesLimitsOfShape (Discrete WalkingPair)
    (SmallEtale.inclusion B S hS F ⋙
      PresheafOfCategories.costructuredArrowToElements F ⋙ e.inv.functor))

/-! ### The charts cover the final object -/

/-- A surjective étale morphism of the big fppf site generates a covering sieve for the étale
topology. -/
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

/-- A morphism of $𝒳$ generates a covering sieve for the étale topology if its image in the base
does. -/
private theorem singleton_inherited_etale_mem (hp : p.IsFiberedInGroupoids) {V W : 𝒳} (f : V ⟶ W)
    (hf : Sieve.generate (Presieve.singleton (p.map f)) ∈
      (BigFppfOver.baseOverTopology B S hS .etale) (p.obj W)) :
    Sieve.generate (Presieve.singleton f) ∈
      BigFppfOver.associatedTopology B S hS p .etale W := by
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨fun _ g _ ↦ hp.isStronglyCartesian g, ?_⟩
  rw [GrothendieckTopology.mem_toPrecoverage_iff, Presieve.map_singleton]
  exact hf

/-- A morphism over $S$ that is surjective and étale generates a covering sieve for the étale
topology on the big fppf site of $S$. -/
private theorem singleton_overEtale_mem {V W : BigFppfOver B S hS} (f : V ⟶ W)
    [Etale (B.inclusion.map f.left)] [Surjective (B.inclusion.map f.left)] :
    Sieve.generate (Presieve.singleton f) ∈ (BigFppfOver.baseOverTopology B S hS .etale) W := by
  rw [GrothendieckTopology.mem_over_iff]
  change (Sieve.generate (Presieve.singleton f)).functorPushforward (Over.forget (B.obj hS)) ∈ _
  rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton]
  exact singleton_etale_mem B f.left

/-- There is an étale chart of the algebraic space $F$ whose object of $𝒳$ covers the final object
of $𝒳$ for the étale topology. -/
theorem exists_restrictionFunctor_coversTop_singleton (hF : IsAlgebraicSpace B S hS F)
    (hp : p.IsFiberedInGroupoids)
    (e : DCAG.RepresentableFibered.EquivalenceOver p
      (presheafOfCategories (F ⋙ typeToCat)).p) :
    ∃ A : SmallEtale B S hS F,
      (BigFppfOver.associatedTopology B S hS p .etale).CoversTop
        (fun _ : Unit ↦ (restrictionFunctor B S hS F p e).obj A) := by
  obtain ⟨U, a, ha, he⟩ := hF.exists_atlas
  let H := schemeChartFunctor B S hS F p e
  let K := BigFppfOver.associatedTopology B S hS p .etale
  suffices h : ∀ V, Sieve.ofObjects (fun _ : Unit ↦ H.obj (CostructuredArrow.mk a)) (H.obj V) ∈
      K (H.obj V) from
    ⟨⟨CostructuredArrow.mk a, he⟩, fun X ↦ K.superset_covering (fun _ _ hf ↦ hf)
      (K.pullback_stable (H.objObjPreimageIso X).inv (h (H.objPreimage X)))⟩
  intro V
  let b : CostructuredArrow.mk (yoneda.map (he.rep.snd V.hom) ≫ V.hom) ⟶ V :=
    CostructuredArrow.homMk (he.rep.snd V.hom)
  let c : CostructuredArrow.mk (yoneda.map (he.rep.snd V.hom) ≫ V.hom) ⟶ CostructuredArrow.mk a :=
    CostructuredArrow.homMk (he.rep.fst' V.hom) (by
      simpa only [CostructuredArrow.mk, Functor.relativelyRepresentable.map_fst'] using
        he.rep.w V.hom)
  refine K.superset_covering ((Sieve.generate_le_iff _ _).mpr ?_)
    (singleton_inherited_etale_mem B S hS p hp (H.map b) ?_)
  · rintro _ _ ⟨⟩
    exact ⟨(), ⟨H.map c⟩⟩
  · have : Etale (B.inclusion.map b.left.left) := he.property_snd V.hom
    have : Surjective (B.inclusion.map b.left.left) := ha.property V.hom (he.rep.fst V.hom)
      (he.rep.snd V.hom) (he.rep.isPullback V.hom)
    exact (congrArg (fun Q : CostructuredArrow yoneda F ⥤ BigFppfOver B S hS ↦
      Sieve.generate (Presieve.singleton (Q.map b)) ∈
        (BigFppfOver.baseOverTopology B S hS .etale) (Q.obj V))
      (schemeChartFunctor_comp B S hS F p e)).mpr (singleton_overEtale_mem B S hS b.left)

/-- The objects of $𝒳$ that belong to the étale charts of the algebraic space $F$ cover the final
object of $𝒳$ for the étale topology. -/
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
