/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Stack/InheritedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.Categories.FiberedCategory.FibreProducts

/-!
# The site structure that a fibred category inherits from its base

Let `(𝒞, K)` be a site and let `p : 𝒮 ⥤ 𝒞` be a fibred category. A family `{xᵢ ⟶ x}` of strongly
cartesian morphisms of `𝒮` is a covering if `{p xᵢ ⟶ p x}` is a covering of `𝒞`. These coverings
make `𝒮` a site: isomorphisms are coverings, coverings of coverings are coverings, and the fibre
products along coverings exist and are coverings.

## Main definitions

* `CategoryTheory.Functor.inheritedPrecoverage`: the coverings of `𝒮`
* `CategoryTheory.Functor.inheritedTopology`: the Grothendieck topology that they generate

## Main results

* `CategoryTheory.Functor.isStronglyCartesian_of_isPullback_of_hasPullback`: a base change of a
  strongly cartesian morphism is strongly cartesian
* `CategoryTheory.Functor.map_isPullback_of_isPullback_of_hasPullback`: `p` preserves these fibre
  products
* `CategoryTheory.Functor.inheritedPrecoverage_hasIsos`,
  `CategoryTheory.Functor.inheritedPrecoverage_isStableUnderComposition`,
  `CategoryTheory.Functor.inheritedPrecoverage_hasPullbacks_of_hasPullbacks`,
  `CategoryTheory.Functor.inheritedPrecoverage_isStableUnderBaseChange_of_hasPullbacks`: the axioms
  of a site

## References

* [Stacks Project, Tag 06N5](https://stacks.math.columbia.edu/tag/06N5)
* [Stacks Project, Tag 06NU](https://stacks.math.columbia.edu/tag/06NU)
* [Stacks Project, Tag 06NV](https://stacks.math.columbia.edu/tag/06NV)
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

namespace Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒮 : Type u₂} [Category.{v₂} 𝒮]

/-! ### Base change in a fibred category, in terms of `IsPullback` -/

section BaseChange

variable (p : 𝒮 ⥤ 𝒞) [p.IsFibered]

/-- Let `φ : x ⟶ z` be a strongly cartesian morphism of a fibred category such that
`p x ×_{p z} p y` exists. If a square with sides `q₁ : w ⟶ y` and `q₂ : w ⟶ x` exhibits `w` as
`y ×_z x`, then `q₁` is strongly cartesian. -/
lemma isStronglyCartesian_of_isPullback_of_hasPullback {x y z w : 𝒮} {φ : x ⟶ z}
    (hφ : p.IsStronglyCartesian (p.map φ) φ) (g : y ⟶ z) [HasPullback (p.map φ) (p.map g)]
    {q₁ : w ⟶ y} {q₂ : w ⟶ x} (hq : IsPullback q₁ q₂ g φ) :
    p.IsStronglyCartesian (p.map q₁) q₁ := by
  have := hφ
  have : HasPullback φ g := IsFibered.hasPullback_of_isStronglyCartesian p φ g
  have := IsFibered.snd_isStronglyCartesian p φ g
  have he : hq.flip.isoPullback.hom ≫ pullback.snd φ g = q₁ := hq.flip.isoPullback_hom_snd
  rw [← he, p.map_comp]
  infer_instance

/-- Let `φ : x ⟶ z` be a strongly cartesian morphism of a fibred category such that
`p x ×_{p z} p y` exists. Then `p` maps a fibre product `y ×_z x` to a fibre product
`p y ×_{p z} p x`. -/
lemma map_isPullback_of_isPullback_of_hasPullback {x y z w : 𝒮} {φ : x ⟶ z}
    (hφ : p.IsStronglyCartesian (p.map φ) φ) (g : y ⟶ z) [HasPullback (p.map φ) (p.map g)]
    {q₁ : w ⟶ y} {q₂ : w ⟶ x} (hq : IsPullback q₁ q₂ g φ) :
    IsPullback (p.map q₁) (p.map q₂) (p.map g) (p.map φ) := by
  have := hφ
  have : HasPullback φ g := IsFibered.hasPullback_of_isStronglyCartesian p φ g
  have hmap := IsFibered.map_isPullback_of_isStronglyCartesian p φ g
  refine (IsPullback.of_iso_pullback ⟨?_⟩
    (p.mapIso hq.flip.isoPullback ≪≫ hmap.isoPullback) ?_ ?_).flip
  · rw [← p.map_comp, ← p.map_comp, hq.flip.w]
  · rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, hmap.isoPullback_hom_fst,
      ← p.map_comp, hq.flip.isoPullback_hom_fst]
  · rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, hmap.isoPullback_hom_snd,
      ← p.map_comp, hq.flip.isoPullback_hom_snd]

end BaseChange

/-! ### The inherited collection of covering families -/

/-- The coverings of a fibred category `p : 𝒮 ⥤ 𝒞` over a site `(𝒞, K)`: the families of strongly
cartesian morphisms whose images form a covering of `𝒞`. -/
def inheritedPrecoverage (p : 𝒮 ⥤ 𝒞) (K : Precoverage 𝒞) : Precoverage 𝒮 where
  coverings x := {S | (∀ ⦃y : 𝒮⦄ (g : y ⟶ x), S g → p.IsStronglyCartesian (p.map g) g) ∧
    S.map p ∈ K (p.obj x)}

variable (p : 𝒮 ⥤ 𝒞) (K : Precoverage 𝒞)

/-- A family that consists of one isomorphism is a covering of `𝒮`. -/
@[stacks 06NU "Axiom (1): isomorphisms cover."]
instance inheritedPrecoverage_hasIsos [Precoverage.HasIsos K] :
    Precoverage.HasIsos (p.inheritedPrecoverage K) where
  mem_coverings_of_isIso f := by
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨⟩
      infer_instance
    · rw [Presieve.map_singleton]
      exact Precoverage.mem_coverings_of_isIso _

/-- A covering of `𝒮` composed with coverings of its members is a covering. -/
@[stacks 06NU "Axiom (2): coverings are stable under composition."]
instance inheritedPrecoverage_isStableUnderComposition
    [Precoverage.IsStableUnderComposition K] :
    Precoverage.IsStableUnderComposition (p.inheritedPrecoverage K) where
  comp_mem_coverings := by
    intro ι x X f hf σ Y g hg
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨q⟩
      have := (hg q.1).1 _ (Presieve.ofArrows.mk q.2)
      have := hf.1 _ (Presieve.ofArrows.mk q.1)
      rw [p.map_comp]
      infer_instance
    · rw [Presieve.map_ofArrows]
      simp only [Functor.map_comp]
      refine Precoverage.comp_mem_coverings (fun i ↦ p.map (f i)) ?_
        (fun i j ↦ p.map (g i j)) fun i ↦ ?_
      · rw [← Presieve.map_ofArrows]; exact hf.2
      · rw [← Presieve.map_ofArrows]; exact (hg i).2

/-- If `{xᵢ ⟶ x}` is a covering of `𝒮` and `y ⟶ x` is a morphism, then the fibre products `xᵢ ×_x y`
exist. -/
@[stacks 06NU "Axiom (3), existence of the fibre products, for a site with `K.HasPullbacks`."]
instance inheritedPrecoverage_hasPullbacks_of_hasPullbacks [p.IsFibered] [K.HasPullbacks] :
    (p.inheritedPrecoverage K).HasPullbacks where
  hasPullbacks_of_mem f hR :=
    { hasPullback := fun {_} {u} hu ↦
        have := hR.1 u hu
        have : HasPullback (p.map u) (p.map f) :=
          (K.hasPullbacks_of_mem (p.map f) hR.2).hasPullback (Presieve.map_map hu)
        IsFibered.hasPullback_of_isStronglyCartesian p u f }

/-- If `{xᵢ ⟶ x}` is a covering of `𝒮` and `y ⟶ x` is a morphism, then `{xᵢ ×_x y ⟶ y}` is a
covering. -/
@[stacks 06NU "Axiom (3), base change of a covering is a covering, given `K.HasPullbacks`."]
instance inheritedPrecoverage_isStableUnderBaseChange_of_hasPullbacks [p.IsFibered]
    [K.HasPullbacks] [Precoverage.IsStableUnderBaseChange K] :
    Precoverage.IsStableUnderBaseChange (p.inheritedPrecoverage K) where
  mem_coverings_of_isPullback := by
    intro ι x X f hR y g P q₁ q₂ h
    have hcart : ∀ i, p.IsStronglyCartesian (p.map (f i)) (f i) := fun i ↦
      hR.1 (f i) (Presieve.ofArrows.mk i)
    have hpb : ∀ i, HasPullback (p.map (f i)) (p.map g) := fun i ↦
      (K.hasPullbacks_of_mem (p.map g) hR.2).hasPullback
        (Presieve.map_map (Presieve.ofArrows.mk i))
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨i⟩
      exact isStronglyCartesian_of_isPullback_of_hasPullback p (hcart i) g (h i)
    · rw [Presieve.map_ofArrows]
      refine Precoverage.mem_coverings_of_isPullback (fun i ↦ p.map (f i)) ?_ (p.map g)
        (fun i ↦ p.map (q₁ i)) (fun i ↦ p.map (q₂ i)) fun i ↦ ?_
      · rw [← Presieve.map_ofArrows]; exact hR.2
      · exact map_isPullback_of_isPullback_of_hasPullback p (hcart i) g (h i)

/-- If `𝒞` has fibre products, then `𝒮` has fibre products along coverings. -/
instance inheritedPrecoverage_hasPullbacks [p.IsFibered] [HasPullbacks 𝒞] :
    (p.inheritedPrecoverage K).HasPullbacks :=
  inheritedPrecoverage_hasPullbacks_of_hasPullbacks p K

/-- If `𝒞` has fibre products, then the coverings of `𝒮` are stable under base change. -/
instance inheritedPrecoverage_isStableUnderBaseChange [p.IsFibered] [HasPullbacks 𝒞]
    [Precoverage.IsStableUnderBaseChange K] :
    Precoverage.IsStableUnderBaseChange (p.inheritedPrecoverage K) :=
  inheritedPrecoverage_isStableUnderBaseChange_of_hasPullbacks p K

/-! ### The inherited topology -/

/-- The Grothendieck topology on a fibred category `p : 𝒮 ⥤ 𝒞` that is inherited from a topology `J`
on `𝒞`: it is generated by the families of strongly cartesian morphisms whose images form a
covering. -/
@[stacks 06NV]
def inheritedTopology (p : 𝒮 ⥤ 𝒞) (J : GrothendieckTopology 𝒞) : GrothendieckTopology 𝒮 :=
  (p.inheritedPrecoverage J.toPrecoverage).toGrothendieck

/-- The inherited topology `p.inheritedTopology J` is the Grothendieck topology generated by the
precoverage `p.inheritedPrecoverage J.toPrecoverage`. -/
lemma inheritedTopology_eq (p : 𝒮 ⥤ 𝒞) (J : GrothendieckTopology 𝒞) :
    p.inheritedTopology J = (p.inheritedPrecoverage J.toPrecoverage).toGrothendieck :=
  rfl

end Functor

end CategoryTheory
