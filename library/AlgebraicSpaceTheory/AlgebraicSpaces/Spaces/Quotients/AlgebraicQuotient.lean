/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quotients/AlgebraicQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Presheaf
public import Preliminaries.Categories.EquivalenceRelation.Transfer
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Étale equivalence relations on schemes and their quotient presheaves

Let `s, t : R ⟶ U` be morphisms of the big fppf site of `S`.  They form an étale equivalence
relation of schemes over `S` if the morphisms they represent do, and the quotient presheaf of the
relation of schemes is that of the relation of presheaves.

## Main definitions

* `AlgebraicGeometry.Space.quotientPresheafIsoPoints`: the comparison of the quotient presheaves.

## Main results

* `AlgebraicGeometry.Space.isEtaleEquivalenceRelation_of_embedding`: an equivalence relation in the
  site is recognized after a fully faithful functor.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 043D](https://stacks.math.columbia.edu/tag/043D)
* [Stacks Project, Tag 046P](https://stacks.math.columbia.edu/tag/046P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₂ u₂ v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- Isomorphic parallel pairs have isomorphic coequalizers. -/
def coequalizerIsoOfIso {A B A' B' : C} (f g : A ⟶ B) (f' g' : A' ⟶ B')
    [HasCoequalizer f g] [HasCoequalizer f' g'] (α : A ≅ A') (β : B ≅ B')
    (hf : f ≫ β.hom = α.hom ≫ f') (hg : g ≫ β.hom = α.hom ≫ g') :
    coequalizer f g ≅ coequalizer f' g' :=
  HasColimit.isoOfNatIso (parallelPair.ext α β hf hg)

/-- The coequalizers of `f, g` and of `g, f` are isomorphic. -/
def coequalizerIsoSwap {A B : C} (f g : A ⟶ B) [HasCoequalizer f g] [HasCoequalizer g f] :
    coequalizer f g ≅ coequalizer g f where
  hom := coequalizer.desc (coequalizer.π g f) (coequalizer.condition g f).symm
  inv := coequalizer.desc (coequalizer.π f g) (coequalizer.condition f g).symm
  hom_inv_id := by apply coequalizer.hom_ext; simp
  inv_hom_id := by apply coequalizer.hom_ext; simp

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

open DCAG.Groupoids (sourceMap targetMap pointsYonedaIso IsEtaleEquivalenceRelation)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The isomorphism `pointsYonedaIso` is natural in the represented object. -/
theorem pointsYonedaIso_naturality {C : Type v} [Category.{u} C] {S : Scheme.{u}} (G : C ⥤ Over S)
    [G.Full] [G.Faithful] {R U : C} (f : R ⟶ U) :
    G.op.whiskerLeft (yoneda.map (G.map f)) ≫ (pointsYonedaIso G U).hom =
      (pointsYonedaIso G R).hom ≫ yoneda.map f := by
  ext T x
  apply G.map_injective
  simp [pointsYonedaIso, DCAG.Groupoids.points, Functor.FullyFaithful.homEquiv,
    Functor.FullyFaithful.ofFullyFaithful]

/-- The source of the pre-relation of `s₀` and `t₀` is the image of `s₀`. -/
private theorem relation_source_eq {R₀ U₀ : BigFppfOver B S hS} (s₀ t₀ : R₀ ⟶ U₀) :
    (relation B S hS s₀ t₀).source = (Over.post (X := B.obj hS) B.inclusion).map s₀ :=
  prod.lift_snd _ _

/-- The target of the pre-relation of `s₀` and `t₀` is the image of `t₀`. -/
private theorem relation_target_eq {R₀ U₀ : BigFppfOver B S hS} (s₀ t₀ : R₀ ⟶ U₀) :
    (relation B S hS s₀ t₀).target = (Over.post (X := B.obj hS) B.inclusion).map t₀ :=
  prod.lift_fst _ _

/-- Étale morphisms `t₀, s₀` that form an equivalence relation in the big fppf site of `S` form an
étale equivalence relation of schemes over `S`. -/
private theorem isEtaleEquivalenceRelation_of_isEquivalenceRelation {R₀ U₀ : BigFppfOver B S hS}
    (s₀ t₀ : R₀ ⟶ U₀) (hsite : IsEquivalenceRelation t₀ s₀)
    (ht : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) t₀)
    (hs : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) s₀) :
    IsEtaleEquivalenceRelation (relation B S hS s₀ t₀) := by
  have : HasFiniteLimits B.Schemes := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits B.inclusion :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks B.inclusion
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  exact isEtaleEquivalenceRelation_relation B S hS s₀ t₀
    (isEquivalenceRelation_map (Over.post (X := B.obj hS) B.inclusion) t₀ s₀ hsite) hs ht

/-- Let `Φ` be a fully faithful functor on the big fppf site of `S` and `i : A ≅ Φ R₀`.  Étale
morphisms `t₀, s₀ : R₀ ⟶ U₀` form an étale equivalence relation of schemes over `S` if `i ≫ Φ t₀`
and `i ≫ Φ s₀` form an equivalence relation. -/
theorem isEtaleEquivalenceRelation_of_embedding {R₀ U₀ : BigFppfOver B S hS} (s₀ t₀ : R₀ ⟶ U₀)
    {D : Type u₂} [Category.{v₂} D] (Φ : BigFppfOver B S hS ⥤ D) [Φ.Full] [Φ.Faithful]
    {A : D} (i : A ≅ Φ.obj R₀)
    (hrel : IsEquivalenceRelation (i.hom ≫ Φ.map t₀) (i.hom ≫ Φ.map s₀))
    (ht : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) t₀)
    (hs : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) s₀) :
    IsEtaleEquivalenceRelation (relation B S hS s₀ t₀) :=
  isEtaleEquivalenceRelation_of_isEquivalenceRelation B S hS s₀ t₀
    (isEquivalenceRelation_of_map_of_iso Φ i t₀ s₀ hrel) ht hs

/-- The source map of the pre-relation of `s₀` and `t₀` is, on points over the site, the morphism
represented by `s₀`. -/
theorem sourceMap_relation_comp_pointsYonedaIso {R₀ U₀ : BigFppfOver B S hS} (s₀ t₀ : R₀ ⟶ U₀) :
    sourceMap (Over.post (X := B.obj hS) B.inclusion) (relation B S hS s₀ t₀) ≫
        (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) U₀).hom =
      (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) R₀).hom ≫ yoneda.map s₀ := by
  change Functor.whiskerLeft (Over.post (X := B.obj hS) B.inclusion).op
    (yoneda.map (relation B S hS s₀ t₀).source) ≫ _ = _
  rw [relation_source_eq]
  exact pointsYonedaIso_naturality _ s₀

/-- The target map of the pre-relation of `s₀` and `t₀` is, on points over the site, the morphism
represented by `t₀`. -/
theorem targetMap_relation_comp_pointsYonedaIso {R₀ U₀ : BigFppfOver B S hS} (s₀ t₀ : R₀ ⟶ U₀) :
    targetMap (Over.post (X := B.obj hS) B.inclusion) (relation B S hS s₀ t₀) ≫
        (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) U₀).hom =
      (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) R₀).hom ≫ yoneda.map t₀ := by
  change Functor.whiskerLeft (Over.post (X := B.obj hS) B.inclusion).op
    (yoneda.map (relation B S hS s₀ t₀).target) ≫ _ = _
  rw [relation_target_eq]
  exact pointsYonedaIso_naturality _ t₀

/-- The quotient presheaf of the pre-relation of `s₀, t₀ : R₀ ⟶ U₀` is that of the pre-relation `j`
of presheaves over `Z` that `t₀` and `s₀` represent. -/
def quotientPresheafIsoPoints {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R : Over Z}
    {R₀ U₀ : BigFppfOver B S hS} {q : yoneda.obj U₀ ⟶ Z} (j : PreRelation R (Over.mk q))
    (s₀ t₀ : R₀ ⟶ U₀) (i : R.left ≅ yoneda.obj R₀)
    (htgt : j.target.left = i.hom ≫ yoneda.map t₀)
    (hsrc : j.source.left = i.hom ≫ yoneda.map s₀) :
    DCAG.Groupoids.quotientPresheaf (Over.post (X := B.obj hS) B.inclusion)
        (relation B S hS s₀ t₀) ≅ quotientPresheaf j :=
  coequalizerIsoOfIso _ _ (yoneda.map s₀) (yoneda.map t₀)
      (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) R₀)
      (pointsYonedaIso (Over.post (X := B.obj hS) B.inclusion) U₀)
      (sourceMap_relation_comp_pointsYonedaIso B S hS s₀ t₀)
      (targetMap_relation_comp_pointsYonedaIso B S hS s₀ t₀) ≪≫
    coequalizerIsoSwap (yoneda.map s₀) (yoneda.map t₀) ≪≫
    coequalizerIsoOfIso (yoneda.map t₀) (yoneda.map s₀) j.target.left j.source.left
      i.symm (Iso.refl _) (by rw [htgt]; simp) (by rw [hsrc]; simp)

end AlgebraicGeometry.Space
