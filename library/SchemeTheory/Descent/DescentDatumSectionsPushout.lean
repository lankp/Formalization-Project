/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumSectionsPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.Descent.SectionsPushoutIntersection
public import SchemeTheory.GroupoidSchemes.DescentDatumInvariantSet

/-!
# Rings of functions on an invariant subset of a descent datum

Let `f : X ⟶ S` be a morphism of schemes, `(V, φ)` a descent datum relative to `f`, and `E` an
invariant subset of `V`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.transitionSectionsIso`: the isomorphism
  `Φ : Γ(E ×[S] X) ≅ Γ(X ×[S] E)` given by `φ`.

## Main results

* `AlgebraicGeometry.DescentDatum.isPushout_sectionsRingOnSubset_transitionSource`,
  `AlgebraicGeometry.DescentDatum.isPushout_sectionsRingOnSubset_transitionTarget`: for `f` a flat
  morphism of affine schemes, both rings are tensor products of `Γ(E)` and `Γ(X)` over `Γ(S)`.
* `AlgebraicGeometry.DescentDatum.structureMap_comp_transitionSectionsIso_hom`,
  `AlgebraicGeometry.DescentDatum.base_comp_transitionSectionsIso_hom`: `Φ` lies over `Γ(X) ⊗ Γ(X)`.

## References

* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-! ### The gluing isomorphism lies over `X ×_S X` -/

/-- The gluing isomorphism on the fibre products in terms of that on the products over `S`. -/
private theorem transitionPullbackIso_hom_eq :
    D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        D.transition.hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := rfl

/-- The gluing isomorphism is compatible with the first projections to `X`. -/
theorem transitionPullbackIso_hom_comp_pullbackFst :
    D.transitionPullbackIso.hom ≫ pullback.fst f (D.over.hom ≫ f) =
      pullback.fst (D.over.hom ≫ f) f ≫ D.over.hom := by
  have h1 : (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
      pullback.fst f (D.over.hom ≫ f) =
      (prod.fst : Over.mk f ⨯ (Over.map f).obj D.over ⟶ Over.mk f).left :=
    Over.prodLeftIsoPullback_hom_fst _ _
  have h2 : (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
      (prod.fst : (Over.map f).obj D.over ⨯ Over.mk f ⟶ (Over.map f).obj D.over).left =
      pullback.fst (D.over.hom ≫ f) f :=
    Over.prodLeftIsoPullback_inv_fst _ _
  rw [transitionPullbackIso_hom_eq, Category.assoc, Category.assoc, h1, ← Over.comp_left,
    DescentData.gluing_hom_fst, Over.comp_left, ← Category.assoc, h2]
  rfl

/-- The gluing isomorphism is compatible with the second projections to `X`. -/
theorem transitionPullbackIso_hom_comp_pullbackSnd :
    D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) ≫ D.over.hom =
      pullback.snd (D.over.hom ≫ f) f := by
  have h1 : (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
      pullback.snd f (D.over.hom ≫ f) =
      (prod.snd : Over.mk f ⨯ (Over.map f).obj D.over ⟶ (Over.map f).obj D.over).left :=
    Over.prodLeftIsoPullback_hom_snd _ _
  have h2 : (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
      (prod.snd : (Over.map f).obj D.over ⨯ Over.mk f ⟶ Over.mk f).left =
      pullback.snd (D.over.hom ≫ f) f :=
    Over.prodLeftIsoPullback_inv_snd _ _
  have h1' : (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
      pullback.snd f (D.over.hom ≫ f) ≫ D.over.hom =
      (prod.snd ≫ structureMap f D.over :
        Over.mk f ⨯ (Over.map f).obj D.over ⟶ Over.mk f).left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.over.hom) h1)
  rw [transitionPullbackIso_hom_eq, Category.assoc, Category.assoc, h1', ← Over.comp_left,
    DescentData.gluing_hom_snd_structureMap, h2]

/-- The inverse of the gluing isomorphism is compatible with the first projections to `X`. -/
theorem transitionPullbackIso_inv_comp_pullbackFst :
    D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f ≫ D.over.hom =
      pullback.fst f (D.over.hom ≫ f) := by
  rw [← D.transitionPullbackIso_hom_comp_pullbackFst, Iso.inv_hom_id_assoc]

/-- The inverse of the gluing isomorphism is compatible with the second projections to `X`. -/
theorem transitionPullbackIso_inv_comp_pullbackSnd :
    D.transitionPullbackIso.inv ≫ pullback.snd (D.over.hom ≫ f) f =
      pullback.snd f (D.over.hom ≫ f) ≫ D.over.hom := by
  rw [← D.transitionPullbackIso_hom_comp_pullbackSnd, Iso.inv_hom_id_assoc]

/-! ### The isomorphism `Φ` of the rings of functions -/

variable (E : Set D.over.left)

/-- The isomorphism `Φ : Γ(E ×[S] X) ≅ Γ(X ×[S] E)` of rings of functions given by the gluing
isomorphism. -/
def transitionSectionsIso
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    (pullback (D.over.hom ≫ f) f).sectionsRingOnSubset
        (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ≅
      (pullback f (D.over.hom ≫ f)).sectionsRingOnSubset
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) where
  hom := Scheme.sectionsRingOnSubsetMap D.transitionPullbackIso.inv _ _ h₂
  inv := Scheme.sectionsRingOnSubsetMap D.transitionPullbackIso.hom _ _ h₁
  hom_inv_id :=
    have h₀ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
        ⇑(𝟙 (pullback (D.over.hom ≫ f) f) : _ ⟶ _) ⁻¹'
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) := Set.Subset.refl _
    (Scheme.sectionsRingOnSubsetMap_comp D.transitionPullbackIso.hom
        D.transitionPullbackIso.inv _ _ _ h₂ h₁).trans
      ((Scheme.sectionsRingOnSubsetMap_congr D.transitionPullbackIso.hom_inv_id _ _ _ h₀).trans
        (Scheme.sectionsRingOnSubsetMap_id _ h₀))
  inv_hom_id :=
    have h₀ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
        ⇑(𝟙 (pullback f (D.over.hom ≫ f)) : _ ⟶ _) ⁻¹'
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := Set.Subset.refl _
    (Scheme.sectionsRingOnSubsetMap_comp D.transitionPullbackIso.inv
        D.transitionPullbackIso.hom _ _ _ h₁ h₂).trans
      ((Scheme.sectionsRingOnSubsetMap_congr D.transitionPullbackIso.inv_hom_id _ _ _ h₀).trans
        (Scheme.sectionsRingOnSubsetMap_id _ h₀))

/-- The restriction along `V ×[S] X ⟶ V` followed by `Φ` is the restriction along the composite
`X ×[S] V ≅ V ×[S] X ⟶ V`. -/
lemma sectionsRingOnSubsetMap_comp_transitionSectionsIso_hom
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
        (D.transitionSectionsIso E h₁ h₂).hom =
      Scheme.sectionsRingOnSubsetMap
        (D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) h₂ :=
  Scheme.sectionsRingOnSubsetMap_comp D.transitionPullbackIso.inv
    (pullback.fst (D.over.hom ≫ f) f) E (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)
    (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) h₂

/-- The isomorphism `Φ` is the pullback of functions along `φ⁻¹`. -/
lemma transitionSectionsIso_hom
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    (D.transitionSectionsIso E h₁ h₂).hom =
      Scheme.sectionsRingOnSubsetMap D.transitionPullbackIso.inv _ _ h₂ := rfl

/-- For `E` invariant, the gluing isomorphism maps `E ×[S] X` into `X ×[S] E`. -/
lemma subset_preimage_transitionPullbackIso_hom (hE : D.IsTransitionInvariantSet E) :
    (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) :=
  fun z hz ↦ D.mem_of_isTransitionInvariantSet E hE z hz

/-- For `E` invariant, the inverse of the gluing isomorphism maps `X ×[S] E` into `E ×[S] X`. -/
lemma subset_preimage_transitionPullbackIso_inv (hE : D.IsTransitionInvariantSet E) :
    (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) :=
  fun z hz ↦ D.mem_of_isTransitionInvariantSet' E hE z hz

/-! ### `Φ` lies over `Γ(X) ⊗_{Γ(S)} Γ(X)` -/

/-- The isomorphism `Φ` is compatible with the maps from `Γ(X)` for the first factor of
`X ×[S] X`. -/
theorem structureMap_comp_transitionSectionsIso_hom (E : Set D.over.left)
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    (D.over.hom.appTop ≫ D.over.left.topToSubset E) ≫
        Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E h₁ h₂).hom =
      (pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := by
  rw [transitionSectionsIso_hom, Category.assoc,
    Scheme.topToSubset_comp_sectionsRingOnSubsetMap_assoc,
    Scheme.topToSubset_comp_sectionsRingOnSubsetMap, ← Category.assoc, ← Category.assoc,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
    D.transitionPullbackIso_inv_comp_pullbackFst]

/-- The isomorphism `Φ` is compatible with the maps from `Γ(X)` for the second factor of
`X ×[S] X`. -/
theorem base_comp_transitionSectionsIso_hom (E : Set D.over.left)
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    ((pullback.snd (D.over.hom ≫ f) f).appTop ≫
          (pullback (D.over.hom ≫ f) f).topToSubset
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) ≫
        (D.transitionSectionsIso E h₁ h₂).hom =
      (D.over.hom.appTop ≫ D.over.left.topToSubset E) ≫
        Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) := by
  rw [transitionSectionsIso_hom, Category.assoc, Category.assoc,
    Scheme.topToSubset_comp_sectionsRingOnSubsetMap,
    Scheme.topToSubset_comp_sectionsRingOnSubsetMap, ← Category.assoc, ← Category.assoc,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
    D.transitionPullbackIso_inv_comp_pullbackSnd]

/-! ### `Γ(E ×_S X)` and `Γ(X ×_S E)` as pushouts -/

variable [IsAffine S] [IsAffine X] [Flat f] [QuasiSeparatedSpace D.over.left]

/-- Let `f` be a flat morphism of affine schemes, `V` quasi-separated, and `E` an intersection of
quasi-compact open subsets. Then `Γ(E ×[S] X)` is the pushout of `Γ(E)` and `Γ(X)` over `Γ(S)`. -/
theorem isPushout_sectionsRingOnSubset_transitionSource {I : Type u} [Nonempty I]
    (U : I → D.over.left.Opens) (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (E : Set D.over.left) (hE : E = ⋂ i, (U i : Set D.over.left)) :
    IsPushout ((D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E) f.appTop
      (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
        (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _))
      ((pullback.snd (D.over.hom ≫ f) f).appTop ≫
        (pullback (D.over.hom ≫ f) f).topToSubset
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :=
  isPushout_sectionsRingOnSubsetMap_of_flat_of_isAffine
    (IsPullback.of_hasPullback (D.over.hom ≫ f) f) U hU E hE

/-- Let `f` be a flat morphism of affine schemes, `V` quasi-separated, and `E` an intersection of
quasi-compact open subsets. Then `Γ(X ×[S] E)` is the pushout of `Γ(E)` and `Γ(X)` over `Γ(S)`. -/
theorem isPushout_sectionsRingOnSubset_transitionTarget {I : Type u} [Nonempty I]
    (U : I → D.over.left.Opens) (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (E : Set D.over.left) (hE : E = ⋂ i, (U i : Set D.over.left)) :
    IsPushout ((D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E) f.appTop
      (Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _))
      ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) :=
  isPushout_sectionsRingOnSubsetMap_of_flat_of_isAffine
    (IsPullback.of_hasPullback f (D.over.hom ≫ f)).flip U hU E hE

end DescentDatum

end AlgebraicGeometry
