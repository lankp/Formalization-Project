/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/DescendedScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import SchemeTheory.Descent.DescentDatumSectionsPushout
public import SchemeTheory.Descent.Germs.MorphismDescent
public import SchemeTheory.Descent.GlueDataOverBase
public import SchemeTheory.Descent.OpenSubsetSingleMorphism
public import SchemeTheory.Descent.Scheme.CanonicalInvariantOpen
public import SchemeTheory.Descent.Scheme.EffectiveCriterion
public import SchemeTheory.Descent.Scheme.OpenSubDatum

/-!
# Schemes that descend a descent datum

Let `f : X ⟶ S` be a morphism of schemes and `(V, φ)` a descent datum relative to `f`. A scheme `U`
over `S` with a morphism `p : V ⟶ U` descends the datum if `V = U ×[S] X` through `p`, and `p` is
invariant under `φ`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.Descended`: a scheme that descends a descent datum.
* `AlgebraicGeometry.DescentDatum.Descended.compare`: the isomorphism between two such schemes.
* `AlgebraicGeometry.DescentDatum.Descended.shrink`: the scheme that descends the restriction to a
  smaller invariant open subset of `V`.
* `AlgebraicGeometry.DescentDatum.ChartFamily`: an invariant open neighbourhood of every point of
  `V` with a scheme that descends the restriction to it.
* `AlgebraicGeometry.DescentDatum.GluedChartFamily`: an invariant open cover of `V` with such
  schemes and their glueing data over `S`.
* `AlgebraicGeometry.DescentDatum.GluedChartFamily.descended`: the glued scheme.

## Main results

* `AlgebraicGeometry.DescentDatum.Descended.isPullback_legs`: `V ×[S] X = V ×[U] V`.
* `AlgebraicGeometry.DescentDatum.Descended.existsUnique_opens_preimage_eq`: an invariant open
  subset of `V` is the preimage of exactly one open subset of `U`.
* `AlgebraicGeometry.DescentDatum.Descended.existsUnique_comp_eq`: the scheme `U` is unique up to
  unique isomorphism.
* `AlgebraicGeometry.DescentDatum.isEffective_of_forall_exists_restrictOpen`: a descent datum is
  effective if every point of `V` has an invariant open neighbourhood on which it is.

## References

* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

/-- Two open subsets of a scheme are equal if they are equal in every member of an open cover. -/
lemma Scheme.opens_eq_of_isOpenCover {Y : Scheme.{u}} {ι : Type*} {U : ι → Y.Opens}
    (hU : TopologicalSpace.IsOpenCover U) {A B : Y.Opens}
    (h : ∀ i, (U i).ι ⁻¹ᵁ A = (U i).ι ⁻¹ᵁ B) : A = B := by
  refine TopologicalSpace.Opens.ext (Set.ext fun y ↦ ?_)
  obtain ⟨i, hi⟩ := hU.exists_mem y
  exact ⟨fun hy ↦ (h i).le (show (⟨y, hi⟩ : (U i).toScheme) ∈ (U i).ι ⁻¹ᵁ A from hy),
    fun hy ↦ (h i).ge (show (⟨y, hi⟩ : (U i).toScheme) ∈ (U i).ι ⁻¹ᵁ B from hy)⟩

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S}

attribute [local implicit_reducible] restrictOpen

/-! ### The inclusion of nested invariant opens -/

section NestedOpens

variable (D : DescentDatum f)

/-- The inclusion of an open subset of `V` in a larger one, as a morphism over `X`. -/
abbrev restrictOpenLE {Z W : D.over.left.Opens} (hle : Z ≤ W) :
    D.restrictOpenObj Z ⟶ D.restrictOpenObj W :=
  Over.homMk (D.over.left.homOfLE hle)
    (by change D.over.left.homOfLE hle ≫ W.ι ≫ D.over.hom = Z.ι ≫ D.over.hom
        rw [← Category.assoc, Scheme.homOfLE_ι])

/-- The inclusion of `Z` in `W` followed by that of `W` in `V` is the inclusion of `Z` in `V`. -/
lemma restrictOpenLE_comp_restrictOpenι {Z W : D.over.left.Opens} (hle : Z ≤ W) :
    D.restrictOpenLE hle ≫ D.restrictOpenι W = D.restrictOpenι Z :=
  Over.OverMorphism.ext (D.over.left.homOfLE_ι hle)

/-- The statement `restrictOpenLE_comp_restrictOpenι` for the schemes over `S`. -/
lemma restrictOpenLEMap_comp_restrictOpenιMap {Z W : D.over.left.Opens} (hle : Z ≤ W) :
    (Over.map f).map (D.restrictOpenLE hle) ≫ D.restrictOpenιMap W = D.restrictOpenιMap Z := by
  rw [restrictOpenιMap, restrictOpenιMap, ← Functor.map_comp,
    D.restrictOpenLE_comp_restrictOpenι hle]

/-- The inclusion of an invariant open subset of `V` in a larger one, as a morphism of the
restricted descent data. -/
def restrictOpenMono {Z W : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hW : D.IsTransitionInvariant W) (hle : Z ≤ W) :
    D.restrictOpen Z hZ ⟶ D.restrictOpen W hW where
  hom _ := D.restrictOpenLE hle
  comm _ _ := by
    rw [← cancel_mono (prod.map (𝟙 (Over.mk f)) (D.restrictOpenιMap W)), Category.assoc,
      Category.assoc, D.restrictOpen_transition_hom_left W hW, ← Category.assoc, prod.map_map,
      Category.comp_id, D.restrictOpenLEMap_comp_restrictOpenιMap hle, prod.map_map,
      Category.comp_id, D.restrictOpenLEMap_comp_restrictOpenιMap hle,
      D.restrictOpen_transition_hom_left Z hZ]

end NestedOpens

/-- A scheme `base` over `S` that descends the descent datum `(V, φ)`: a morphism `proj : V ⟶ base`
with `V = base ×[S] X` that is invariant under `φ`. -/
structure Descended (D : DescentDatum f) where
  /-- The scheme over `S` that the datum descends to. -/
  base : Over S
  /-- The morphism from the scheme of the datum. -/
  proj : D.over.left ⟶ base.left
  /-- The scheme of the datum is the fibre product `base ×[S] X`. -/
  isPullback : IsPullback D.over.hom proj f base.hom
  /-- The morphism is invariant under the gluing isomorphism. -/
  proj_invariant : D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) ≫ proj =
    pullback.fst (D.over.hom ≫ f) f ≫ proj

namespace Descended

variable {D D' : DescentDatum f}

/-- A descent datum that a scheme descends is effective. -/
theorem isEffective (Q : D.Descended) : D.IsEffective :=
  DescentData.isEffective_of_isPullback Q.base Q.proj Q.isPullback.flip Q.proj_invariant

/-- The projection of a descended scheme is surjective. -/
instance (Q : D.Descended) [Surjective f] : Surjective Q.proj :=
  MorphismProperty.of_isPullback Q.isPullback inferInstance

/-- The projection of a descended scheme is flat. -/
instance (Q : D.Descended) [Flat f] : Flat Q.proj :=
  MorphismProperty.of_isPullback Q.isPullback inferInstance

/-- The projection of a descended scheme is quasi-compact. -/
instance (Q : D.Descended) [QuasiCompact f] : QuasiCompact Q.proj :=
  MorphismProperty.of_isPullback Q.isPullback inferInstance

variable (Q : D.Descended)

include Q in
/-- If `U` descends the descent datum `(V, φ)`, then `V ×[S] X` is the fibre product `V ×[U] V`. -/
theorem isPullback_legs :
    IsPullback (D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f))
      (pullback.fst (D.over.hom ≫ f) f) Q.proj Q.proj := by
  have hpb : IsPullback D.over.hom Q.proj f Q.base.hom := Q.isPullback
  have hs : IsPullback (pullback.snd (D.over.hom ≫ f) f)
      (pullback.fst (D.over.hom ≫ f) f) f (Q.proj ≫ Q.base.hom) := by
    rw [← hpb.w]
    exact (IsPullback.of_hasPullback (D.over.hom ≫ f) f).flip
  have hmain := IsPullback.of_right' hs hpb
  have heq : hpb.lift (pullback.snd (D.over.hom ≫ f) f)
        (pullback.fst (D.over.hom ≫ f) f ≫ Q.proj) (by rw [hs.w, Category.assoc]) =
      D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) := by
    refine hpb.hom_ext ?_ ?_
    · rw [hpb.lift_fst, Category.assoc]
      exact (D.transitionPullbackIso_hom_comp_pullbackSnd).symm
    · rw [hpb.lift_snd, Category.assoc]
      exact Q.proj_invariant.symm
  rw [heq] at hmain
  exact hmain

include Q in
/-- Let `f` be surjective, flat and quasi-compact. An invariant open subset of `V` is the preimage
of exactly one open subset of the descended scheme. -/
theorem existsUnique_opens_preimage_eq [Surjective f] [Flat f] [QuasiCompact f]
    (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W) :
    ∃! W₀ : Q.base.left.Opens, Q.proj ⁻¹ᵁ W₀ = W := by
  have hpb := Q.isPullback_legs
  have hesurj : Function.Surjective hpb.isoPullback.hom.base :=
    (Scheme.homeoOfIso hpb.isoPullback).surjective
  refine existsUnique_opens_preimage_eq_of_flat_of_quasiCompact_of_surjective
    Q.proj W (hesurj.preimage_injective ?_)
  change (hpb.isoPullback.hom ≫ pullback.fst Q.proj Q.proj).base ⁻¹' (W : Set _) =
    (hpb.isoPullback.hom ≫ pullback.snd Q.proj Q.proj).base ⁻¹' (W : Set _)
  rw [hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd]
  exact DescentData.preimage_transition_snd_eq_preimage_fst D W hW

/-- The composite of a morphism of descent data with `proj` is invariant under the gluing
isomorphism of the source. -/
theorem comp_proj_invariant (g : D' ⟶ D) (R : D.Descended) :
    D'.transitionPullbackIso.hom ≫ pullback.snd f (D'.over.hom ≫ f) ≫
        ((g.hom ()).left ≫ R.proj) =
      pullback.fst (D'.over.hom ≫ f) f ≫ ((g.hom ()).left ≫ R.proj) := by
  rw [← DescentDatum.homTargetMap_comp_snd_assoc g R.proj,
    ← DescentDatum.homSourceMap_comp_fst_assoc g R.proj, ← Category.assoc,
    ← DescentDatum.transitionPullbackIso_naturality g, Category.assoc, R.proj_invariant]

/-! ### The descended scheme of a canonical datum, and effectivity unbundled -/

/-- If a descent datum is isomorphic to the canonical descent datum of `U`, then `U` descends it. -/
def ofIso {U : Over S} (e : (DescentData.canonicalFunctor f).obj U ≅ D) : D.Descended where
  base := U
  proj := (e.inv.hom ()).left ≫ DescentData.canonicalProj f U
  isPullback := by
    refine (DescentData.isPullback_canonicalProj f U).of_iso
      ((Over.forget X).mapIso ((DescentData.evaluation ()).mapIso e)) (Iso.refl X)
      (Iso.refl U.left) (Iso.refl S) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id]
      exact (Over.w (e.hom.hom ())).symm
    · rw [Iso.refl_hom, Category.comp_id]
      have h : (e.hom.hom ()).left ≫ (e.inv.hom ()).left = 𝟙 _ := by
        rw [← Over.comp_left, ← DescentData.comp_hom, e.hom_inv_id, DescentData.id_hom,
          Over.id_left]
      change _ = (e.hom.hom ()).left ≫ (e.inv.hom ()).left ≫ DescentData.canonicalProj f U
      rw [← Category.assoc, h, Category.id_comp]
  proj_invariant := by
    rw [← DescentDatum.homTargetMap_comp_snd_assoc e.inv (DescentData.canonicalProj f U),
      ← DescentDatum.homSourceMap_comp_fst_assoc e.inv (DescentData.canonicalProj f U),
      ← Category.assoc, ← DescentDatum.transitionPullbackIso_naturality e.inv,
      Category.assoc, DescentData.canonical_transition_comp_canonicalProj f U]

/-! ### Two descended schemes of one datum are canonically isomorphic -/

/-- The morphism `Q'.proj` has the same composites with the two projections of the fibre product of
`Q.proj` with itself. -/
theorem fst_comp_proj (Q' : D.Descended) :
    pullback.fst Q.proj Q.proj ≫ Q'.proj = pullback.snd Q.proj Q.proj ≫ Q'.proj := by
  have hiso := Q.isPullback_legs
  rw [← cancel_epi hiso.isoPullback.hom, ← Category.assoc, ← Category.assoc,
    hiso.isoPullback_hom_fst, hiso.isoPullback_hom_snd]
  exact Q'.proj_invariant

variable [Surjective f] [Flat f] [QuasiCompact f]

include Q in
/-- Let `f` be surjective, flat and quasi-compact. There is exactly one morphism between two schemes
that descend the same datum compatible with the morphisms from `V`. -/
theorem existsUnique_comp_eq (Q' : D.Descended) :
    ∃! e : Q.base.left ⟶ Q'.base.left, Q.proj ≫ e = Q'.proj := by
  obtain ⟨ψ, hψ⟩ := exists_desc_of_surjective_flat_quasiCompact' Q.proj Q'.proj
    (Q.fst_comp_proj Q')
  exact ⟨ψ, hψ, fun ψ' hψ' ↦ eq_of_comp_eq_of_surjective_of_flat Q.proj (hψ'.trans hψ.symm)⟩

/-- The morphism between two schemes that descend the same datum. -/
def compare (Q' : D.Descended) : Q.base.left ⟶ Q'.base.left :=
  (Q.existsUnique_comp_eq Q').choose

/-- The morphism `compare` is compatible with the morphisms from `V`. -/
@[reassoc (attr := simp)]
lemma proj_comp_compare (Q' : D.Descended) : Q.proj ≫ Q.compare Q' = Q'.proj :=
  (Q.existsUnique_comp_eq Q').choose_spec.1

include Q in
/-- A morphism compatible with the morphisms from `V` is `compare`. -/
lemma eq_compare (Q' : D.Descended) {e : Q.base.left ⟶ Q'.base.left}
    (he : Q.proj ≫ e = Q'.proj) : e = Q.compare Q' :=
  (Q.existsUnique_comp_eq Q').choose_spec.2 e he

/-- The morphism `compare` of a scheme with itself is the identity. -/
@[simp]
lemma compare_self : Q.compare Q = 𝟙 _ :=
  (Q.eq_compare Q (Category.comp_id _)).symm

/-- The morphisms `compare` are compatible with composition. -/
@[reassoc (attr := simp)]
lemma compare_comp_compare (Q' Q'' : D.Descended) :
    Q.compare Q' ≫ Q'.compare Q'' = Q.compare Q'' :=
  Q.eq_compare Q'' (e := Q.compare Q' ≫ Q'.compare Q'')
    (by rw [← Category.assoc, proj_comp_compare, proj_comp_compare])

/-- The morphism `compare` is an isomorphism. -/
instance isIso_compare (Q' : D.Descended) : IsIso (Q.compare Q') :=
  ⟨Q'.compare Q, by rw [compare_comp_compare, compare_self],
    by rw [compare_comp_compare, compare_self]⟩

/-! ### The chart over a smaller invariant open -/

section Shrink

variable {D : DescentDatum f} {W : D.over.left.Opens} {hW : D.IsTransitionInvariant W}
  (Q : (D.restrictOpen W hW).Descended)

omit [Surjective f] [Flat f] [QuasiCompact f] in
/-- The intersection of an invariant open subset with `W` is invariant for the restriction of the
datum to `W`. -/
theorem isTransitionInvariant_ι_preimage {Z : D.over.left.Opens}
    (hZ : D.IsTransitionInvariant Z) :
    (D.restrictOpen W hW).IsTransitionInvariant (W.ι ⁻¹ᵁ Z) :=
  DescentDatum.isTransitionInvariant_preimage (D.restrictOpenHom W hW) hZ

/-- The open subset of the descended scheme whose preimage is the given invariant open subset of
`V`. -/
@[implicit_reducible]
def shrinkOpens {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) : Q.base.left.Opens :=
  (Q.existsUnique_opens_preimage_eq (W.ι ⁻¹ᵁ Z) (isTransitionInvariant_ι_preimage hZ)).choose

/-- The preimage of `shrinkOpens` is the given open subset. -/
@[simp]
lemma proj_preimage_shrinkOpens {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) :
    Q.proj ⁻¹ᵁ Q.shrinkOpens hZ = W.ι ⁻¹ᵁ Z :=
  (Q.existsUnique_opens_preimage_eq (W.ι ⁻¹ᵁ Z)
    (isTransitionInvariant_ι_preimage hZ)).choose_spec.1

/-- An open subset with the preimage of `shrinkOpens` is `shrinkOpens`. -/
lemma eq_shrinkOpens {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    {O : Q.base.left.Opens} (hO : Q.proj ⁻¹ᵁ O = W.ι ⁻¹ᵁ Z) : O = Q.shrinkOpens hZ :=
  (Q.existsUnique_opens_preimage_eq (W.ι ⁻¹ᵁ Z)
    (isTransitionInvariant_ι_preimage hZ)).choose_spec.2 O hO

/-- The open subset `shrinkOpens` depends only on the given open subset. -/
lemma shrinkOpens_congr {Z Z' : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hZ' : D.IsTransitionInvariant Z') (h : Z = Z') :
    Q.shrinkOpens hZ = Q.shrinkOpens hZ' := by
  subst h; rfl

/-- The given open subset `Z` as the preimage of `shrinkOpens`. -/
def shrinkIso {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    Z.toScheme ≅ (Q.proj ⁻¹ᵁ Q.shrinkOpens hZ).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.over.left.homOfLE hle) (Q.proj ⁻¹ᵁ Q.shrinkOpens hZ).ι
    (by simp only [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
      Scheme.opensRange_homOfLE, Q.proj_preimage_shrinkOpens])

/-- The isomorphism `shrinkIso` followed by the inclusion is the inclusion of `Z` in `W`. -/
lemma shrinkIso_hom_ι {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    (Q.shrinkIso hZ hle).hom ≫ (Q.proj ⁻¹ᵁ Q.shrinkOpens hZ).ι =
      D.over.left.homOfLE hle :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The morphism from `Z` to `shrinkOpens`. -/
@[implicit_reducible]
def shrinkProj {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    Z.toScheme ⟶ (Q.shrinkOpens hZ).toScheme :=
  (Q.shrinkIso hZ hle).hom ≫ (Q.proj ∣_ Q.shrinkOpens hZ)

/-- The morphism `shrinkProj` followed by the inclusion is the restriction of `proj`. -/
@[reassoc]
lemma shrinkProj_comp_ι {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hle : Z ≤ W) :
    Q.shrinkProj hZ hle ≫ (Q.shrinkOpens hZ).ι = D.over.left.homOfLE hle ≫ Q.proj := by
  rw [shrinkProj, Category.assoc, morphismRestrict_ι, ← Category.assoc, Q.shrinkIso_hom_ι]

/-- The open subscheme `shrinkOpens` descends the restriction of the datum to `Z`. -/
@[implicit_reducible]
def shrink {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    (D.restrictOpen Z hZ).Descended where
  base := Over.mk ((Q.shrinkOpens hZ).ι ≫ Q.base.hom)
  proj := Q.shrinkProj hZ hle
  isPullback := by
    have s : IsPullback (Q.shrinkProj hZ hle) (D.over.left.homOfLE hle)
        (Q.shrinkOpens hZ).ι Q.proj :=
      (isPullback_morphismRestrict Q.proj (Q.shrinkOpens hZ)).of_iso'
        (Q.shrinkIso hZ hle) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; rfl)
        (by rw [Iso.refl_hom, Category.comp_id]; exact Q.shrinkIso_hom_ι hZ hle)
        (by simp) (by simp)
    have h := s.paste_vert Q.isPullback.flip
    rw [show D.over.left.homOfLE hle ≫ (D.restrictOpen W hW).over.hom =
        (D.restrictOpen Z hZ).over.hom from by
      change D.over.left.homOfLE hle ≫ W.ι ≫ D.over.hom = Z.ι ≫ D.over.hom
      rw [← Category.assoc, Scheme.homOfLE_ι]] at h
    exact h.flip
  proj_invariant := by
    refine (cancel_mono (Q.shrinkOpens hZ).ι).mp ?_
    rw [Category.assoc, Category.assoc, Q.shrinkProj_comp_ι, Category.assoc,
      Q.shrinkProj_comp_ι]
    exact comp_proj_invariant (D.restrictOpenMono hZ hW hle) Q

/-- The morphism from `Z` to the scheme `shrink`. -/
@[simp]
lemma shrink_proj {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    (Q.shrink hZ hle).proj = Q.shrinkProj hZ hle := rfl

/-- The scheme `shrink` over `S`. -/
@[simp]
lemma shrink_base {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z) (hle : Z ≤ W) :
    (Q.shrink hZ hle).base = Over.mk ((Q.shrinkOpens hZ).ι ≫ Q.base.hom) := rfl

/-- The morphism `shrinkProj` is surjective. -/
instance surjective_shrinkProj {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hle : Z ≤ W) : Surjective (Q.shrinkProj hZ hle) :=
  inferInstanceAs (Surjective (Q.shrink hZ hle).proj)

/-- The morphism `shrinkProj` is flat. -/
instance flat_shrinkProj {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hle : Z ≤ W) : Flat (Q.shrinkProj hZ hle) :=
  inferInstanceAs (Flat (Q.shrink hZ hle).proj)

/-- The morphism `shrinkProj` is an epimorphism. -/
instance epi_shrinkProj {Z : D.over.left.Opens} (hZ : D.IsTransitionInvariant Z)
    (hle : Z ≤ W) : Epi (Q.shrinkProj hZ hle) :=
  Flat.epi_of_flat_of_surjective _

end Shrink

end Descended

/-- An effective descent datum is descended by a scheme. -/
theorem nonempty_descended_of_isEffective {D : DescentDatum f} (hD : D.IsEffective) :
    Nonempty D.Descended :=
  ⟨Descended.ofIso hD.getIso⟩

/-! ### Families of charts glued over the base -/

/-- A glueing datum over `S`, an invariant open cover of `V` with the same index set, and a morphism
from every member to the scheme with the same index that descends the restriction of the datum,
compatibly with the glueing. -/
structure GluedChartFamily (D : DescentDatum f) where
  /-- The glueing datum over `S`. -/
  glue : Scheme.GlueDataOverBase S
  /-- The members of the cover of `V`. -/
  opens : glue.J → D.over.left.Opens
  /-- They cover `V`. -/
  isOpenCover : TopologicalSpace.IsOpenCover opens
  /-- They are invariant. -/
  invariant : ∀ i, D.IsTransitionInvariant (opens i)
  /-- The morphism from the `i`-th member of the cover to the `i`-th scheme. -/
  proj : ∀ i, (opens i).toScheme ⟶ glue.obj i
  /-- The `i`-th member is the base change of the `i`-th scheme to `X`. -/
  isPullback : ∀ i, IsPullback ((opens i).ι ≫ D.over.hom) (proj i) f (glue.proj i)
  /-- The `i`-th morphism is invariant under the gluing isomorphism. -/
  proj_invariant : ∀ i, (D.restrictOpen (opens i) (invariant i)).transitionPullbackIso.hom ≫
      pullback.snd f ((D.restrictOpen (opens i) (invariant i)).over.hom ≫ f) ≫ proj i =
    pullback.fst ((D.restrictOpen (opens i) (invariant i)).over.hom ≫ f) f ≫ proj i
  /-- The morphisms to the glued scheme agree on intersections. -/
  proj_comp_ι : ∀ i j, D.over.left.homOfLE (inf_le_left : opens i ⊓ opens j ≤ opens i) ≫
      proj i ≫ glue.ι i =
    D.over.left.homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j) ≫ proj j ≫ glue.ι j
  /-- The preimage of the overlap of the `i`-th and the `j`-th scheme is the intersection of the
  members. -/
  proj_preimage_overlap : ∀ i j, proj i ⁻¹ᵁ glue.overlap i j = (opens i).ι ⁻¹ᵁ opens j

namespace GluedChartFamily

variable {D : DescentDatum f} (C : D.GluedChartFamily)

/-- The open cover of `V` by the members of the family. -/
@[implicit_reducible]
def cover : D.over.left.OpenCover :=
  D.over.left.openCoverOfIsOpenCover C.opens C.isOpenCover

/-- The morphisms to the glued scheme agree on the fibre product of two members. -/
lemma pullbackFst_comp_proj_comp_ι (i j : C.glue.J) :
    pullback.fst (C.opens i).ι (C.opens j).ι ≫ C.proj i ≫ C.glue.ι i =
      pullback.snd (C.opens i).ι (C.opens j).ι ≫ C.proj j ≫ C.glue.ι j := by
  rw [← (isPullback_opens_inf (C.opens i) (C.opens j)).isoPullback_inv_fst,
    ← (isPullback_opens_inf (C.opens i) (C.opens j)).isoPullback_inv_snd, Category.assoc,
    Category.assoc, C.proj_comp_ι i j]

/-- The morphism from `V` to the glued scheme. -/
@[implicit_reducible]
def glueProj : D.over.left ⟶ C.glue.glued :=
  C.cover.glueMorphisms (fun i ↦ C.proj i ≫ C.glue.ι i) C.pullbackFst_comp_proj_comp_ι

/-- The morphism `glueProj` on a member of the cover. -/
@[reassoc]
lemma ι_comp_glueProj (i : C.glue.J) :
    (C.opens i).ι ≫ C.glueProj = C.proj i ≫ C.glue.ι i :=
  Scheme.Cover.ι_glueMorphisms C.cover _ _ i

/-- The preimage of the `i`-th scheme under `glueProj` is the `i`-th member of the cover. -/
lemma glueProj_preimage_opensRange (i : C.glue.J) :
    C.glueProj ⁻¹ᵁ (C.glue.ι i).opensRange = C.opens i := by
  refine Scheme.opens_eq_of_isOpenCover C.isOpenCover fun j ↦ ?_
  calc (C.opens j).ι ⁻¹ᵁ (C.glueProj ⁻¹ᵁ (C.glue.ι i).opensRange)
      = (C.proj j ≫ C.glue.ι j) ⁻¹ᵁ (C.glue.ι i).opensRange := by
        rw [← Scheme.Hom.comp_preimage, C.ι_comp_glueProj j]
    _ = C.proj j ⁻¹ᵁ (C.glue.ι j ⁻¹ᵁ (C.glue.ι i).opensRange) := Scheme.Hom.comp_preimage _ _ _
    _ = C.proj j ⁻¹ᵁ C.glue.overlap j i := by rw [C.glue.preimage_opensRange_ι j i]
    _ = (C.opens j).ι ⁻¹ᵁ C.opens i := C.proj_preimage_overlap j i

/-- The `i`-th member of the cover as the preimage of the `i`-th scheme. -/
@[implicit_reducible]
def gluedPreimageIso (i : C.glue.J) :
    (C.opens i).toScheme ≅ (C.glueProj ⁻¹ᵁ (C.glue.ι i).opensRange).toScheme :=
  D.over.left.isoOfEq (C.glueProj_preimage_opensRange i).symm

/-- The `i`-th member of the cover is the fibre product of the `i`-th scheme and `V` over the glued
scheme. -/
lemma isPullback_proj_glueProj (i : C.glue.J) :
    IsPullback (C.proj i) (C.opens i).ι (C.glue.ι i) C.glueProj := by
  refine (isPullback_morphismRestrict C.glueProj (C.glue.ι i).opensRange).of_iso'
    (C.gluedPreimageIso i) (C.glue.ι i).isoOpensRange (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ (by simp)
  · refine (cancel_mono (C.glue.ι i).opensRange.ι).mp ?_
    rw [Category.assoc, morphismRestrict_ι, Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, ← C.ι_comp_glueProj i, ← Category.assoc]
    exact congrArg (· ≫ C.glueProj) (Scheme.isoOfEq_hom_ι _ _)
  · rw [Iso.refl_hom, Category.comp_id]
    exact Scheme.isoOfEq_hom_ι _ _
  · rw [Iso.refl_hom, Category.comp_id]
    exact Scheme.Hom.isoOpensRange_hom_ι _

/-- The open cover of the glued scheme. -/
@[implicit_reducible]
def gluedCover : C.glue.glued.OpenCover where
  I₀ := C.glue.J
  X i := C.glue.obj i
  f i := C.glue.ι i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun y ↦ C.glue.ι_jointly_surjective y, fun _ ↦ inferInstance⟩

/-- The scheme `V` is the base change of the glued scheme to `X`. -/
lemma isPullback_glueProj : IsPullback C.glueProj D.over.hom C.glue.toBase f := by
  refine Precoverage.ZeroHypercover.isPullback_of_forall_isPullback C.glueProj D.over.hom
    C.glue.toBase f C.gluedCover fun i ↦ ?_
  refine (C.isPullback i).flip.of_iso
    (C.isPullback_proj_glueProj i).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact ((C.isPullback_proj_glueProj i).flip.isoPullback_hom_snd).symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc]
    exact congrArg (· ≫ D.over.hom)
      ((C.isPullback_proj_glueProj i).flip.isoPullback_hom_fst).symm
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
    exact (C.glue.ι_toBase i).symm

/-- The part of `V ×[S] X` over the `i`-th member `W` of the cover, mapped to `W ×[S] X`. -/
@[implicit_reducible]
def sourcePart (i : C.glue.J) :
    (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).toScheme ⟶
      pullback ((D.restrictOpen (C.opens i) (C.invariant i)).over.hom ≫ f) f :=
  pullback.lift (pullback.fst (D.over.hom ≫ f) f ∣_ C.opens i)
    ((pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).ι ≫ pullback.snd (D.over.hom ≫ f) f)
    (by
      change (pullback.fst (D.over.hom ≫ f) f ∣_ C.opens i) ≫
          ((C.opens i).ι ≫ D.over.hom) ≫ f =
        ((pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).ι ≫
          pullback.snd (D.over.hom ≫ f) f) ≫ f
      rw [Category.assoc, ← Category.assoc ((pullback.fst (D.over.hom ≫ f) f) ∣_ C.opens i),
        morphismRestrict_ι, Category.assoc, Category.assoc, pullback.condition])

/-- The morphism `sourcePart` followed by the inclusion of `W ×[S] X` in `V ×[S] X` is the inclusion
of the part. -/
lemma sourcePart_comp_homSourceMap (i : C.glue.J) :
    C.sourcePart i ≫
        DescentDatum.homSourceMap (D.restrictOpenHom (C.opens i) (C.invariant i)) =
      (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).ι := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, DescentDatum.homSourceMap_comp_fst,
      DescentDatum.restrictOpenHom_hom_left, sourcePart, ← Category.assoc, pullback.lift_fst,
      morphismRestrict_ι]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, sourcePart, pullback.lift_snd]

/-- The open cover of `V ×[S] X` by the parts over the members of the cover. -/
@[implicit_reducible]
def sourceCover : (pullback (D.over.hom ≫ f) f).OpenCover :=
  (pullback (D.over.hom ≫ f) f).openCoverOfIsOpenCover
    (fun i ↦ pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i)
    (TopologicalSpace.IsOpenCover.mk (by
      rw [← Scheme.Hom.preimage_iSup, C.isOpenCover.iSup_eq_top, Scheme.Hom.preimage_top]))

/-- The morphism `glueProj` is invariant under the gluing isomorphism on every member of the
cover. -/
lemma homSourceMap_comp_glueProj_invariant (i : C.glue.J) :
    DescentDatum.homSourceMap (D.restrictOpenHom (C.opens i) (C.invariant i)) ≫
        D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) ≫ C.glueProj =
      DescentDatum.homSourceMap (D.restrictOpenHom (C.opens i) (C.invariant i)) ≫
        pullback.fst (D.over.hom ≫ f) f ≫ C.glueProj := by
  rw [← Category.assoc, DescentDatum.transitionPullbackIso_naturality, Category.assoc,
    DescentDatum.homTargetMap_comp_snd_assoc, DescentDatum.homSourceMap_comp_fst_assoc,
    DescentDatum.restrictOpenHom_hom_left, C.ι_comp_glueProj i,
    reassoc_of% (C.proj_invariant i)]

/-- The morphism `glueProj` is invariant under the gluing isomorphism. -/
lemma glueProj_invariant :
    D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) ≫ C.glueProj =
      pullback.fst (D.over.hom ≫ f) f ≫ C.glueProj := by
  refine Scheme.Cover.hom_ext C.sourceCover _ _ fun (i : C.glue.J) ↦ ?_
  change (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).ι ≫ _ =
    (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ C.opens i).ι ≫ _
  rw [← C.sourcePart_comp_homSourceMap i, Category.assoc, Category.assoc,
    C.homSourceMap_comp_glueProj_invariant i]

/-- The glued scheme descends the datum. -/
@[implicit_reducible]
def descended : D.Descended where
  base := Over.mk C.glue.toBase
  proj := C.glueProj
  isPullback := C.isPullback_glueProj.flip
  proj_invariant := C.glueProj_invariant

end GluedChartFamily

/-! ### Families of charts -/

/-- An invariant open neighbourhood of every point of `V` with a scheme that descends the
restriction of the datum to it. -/
structure ChartFamily (D : DescentDatum f) where
  /-- The neighbourhood of a point. -/
  opens : D.over.left → D.over.left.Opens
  /-- The neighbourhoods are invariant. -/
  invariant (v : D.over.left) : D.IsTransitionInvariant (opens v)
  /-- The scheme that descends the restriction to a neighbourhood. -/
  chart (v : D.over.left) : (D.restrictOpen (opens v) (invariant v)).Descended
  /-- A point lies in its neighbourhood. -/
  mem (v : D.over.left) : v ∈ opens v

namespace ChartFamily

variable {D : DescentDatum f} (C : D.ChartFamily)

/-- The neighbourhoods cover `V`. -/
lemma isOpenCover : TopologicalSpace.IsOpenCover C.opens :=
  top_le_iff.mp fun v _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨v, C.mem v⟩

/-- The intersection of two neighbourhoods is invariant. -/
theorem invariant_inf (v w : D.over.left) :
    D.IsTransitionInvariant (C.opens v ⊓ C.opens w) :=
  DescentDatum.isTransitionInvariant_inf D (C.invariant v) (C.invariant w)

/-- The intersection of three neighbourhoods is invariant. -/
theorem invariant_inf₃ (v w x : D.over.left) :
    D.IsTransitionInvariant (C.opens v ⊓ C.opens w ⊓ C.opens x) :=
  DescentDatum.isTransitionInvariant_inf D (C.invariant_inf v w) (C.invariant x)

variable [Surjective f] [Flat f] [QuasiCompact f]

/-- The open subset of the scheme of `v` with preimage the intersection of the neighbourhoods of `v`
and `w`. -/
@[implicit_reducible]
def overlap (v w : D.over.left) : (C.chart v).base.left.Opens :=
  (C.chart v).shrinkOpens (C.invariant_inf v w)

/-- The open subscheme of the scheme of `v` that descends the restriction to the intersection of the
neighbourhoods of `v` and `w`. -/
@[implicit_reducible]
def interChart (v w : D.over.left) :
    (D.restrictOpen (C.opens v ⊓ C.opens w) (C.invariant_inf v w)).Descended :=
  (C.chart v).shrink (C.invariant_inf v w) inf_le_left

/-- The open subscheme of the scheme of `w` that descends the restriction to the intersection of the
neighbourhoods of `v` and `w`. -/
@[implicit_reducible]
def interChart' (v w : D.over.left) :
    (D.restrictOpen (C.opens v ⊓ C.opens w) (C.invariant_inf v w)).Descended :=
  (C.chart w).shrink (C.invariant_inf v w) inf_le_right

/-- The morphism to `interChart` is surjective. -/
instance (v w : D.over.left) : Surjective (C.interChart v w).proj := inferInstance

/-- The morphism to `interChart` is flat. -/
instance (v w : D.over.left) : Flat (C.interChart v w).proj := inferInstance

/-- The morphism to `interChart` is an epimorphism. -/
instance epi_interChart_proj (v w : D.over.left) : Epi (C.interChart v w).proj :=
  Flat.epi_of_flat_of_surjective _

/-- The open subset of the scheme of `w` for the neighbourhoods of `v` and `w` does not depend on
their order. -/
lemma shrinkOpens_inf_comm (v w : D.over.left) :
    (C.chart w).shrinkOpens (C.invariant_inf v w) = C.overlap w v :=
  (C.chart w).shrinkOpens_congr _ _ (inf_comm _ _)

/-- The isomorphism between the overlaps in the schemes of `v` and `w`. -/
@[implicit_reducible]
def t (v w : D.over.left) : (C.overlap v w).toScheme ⟶ (C.overlap w v).toScheme :=
  (C.interChart v w).compare (C.interChart' v w) ≫
    ((C.chart w).base.left.isoOfEq (C.shrinkOpens_inf_comm v w)).hom

/-- The morphism to `interChart` in the scheme of `v` is the restriction of the morphism from the
neighbourhood of `v`. -/
lemma interChart_proj_comp_ι (v w : D.over.left) :
    (C.interChart v w).proj ≫ (C.overlap v w).ι =
      D.over.left.homOfLE (inf_le_left : C.opens v ⊓ C.opens w ≤ C.opens v) ≫
        (C.chart v).proj :=
  (C.chart v).shrinkProj_comp_ι _ _

/-- The morphism to `interChart'` in the scheme of `w` is the restriction of the morphism from the
neighbourhood of `w`. -/
lemma interChart'_proj_comp_ι (v w : D.over.left) :
    (C.interChart' v w).proj ≫ ((C.chart w).shrinkOpens (C.invariant_inf v w)).ι =
      D.over.left.homOfLE (inf_le_right : C.opens v ⊓ C.opens w ≤ C.opens w) ≫
        (C.chart w).proj :=
  (C.chart w).shrinkProj_comp_ι _ _

/-- The morphism to `interChart` followed by `t` is the restriction of the morphism from the
neighbourhood of `w`. -/
lemma interChart_proj_comp_t_comp_ι (v w : D.over.left) :
    (C.interChart v w).proj ≫ C.t v w ≫ (C.overlap w v).ι =
      D.over.left.homOfLE (inf_le_right : C.opens v ⊓ C.opens w ≤ C.opens w) ≫
        (C.chart w).proj := by
  simp only [t, Category.assoc, Scheme.isoOfEq_hom_ι,
    Descended.proj_comp_compare_assoc]
  exact C.interChart'_proj_comp_ι v w

omit [Surjective f] [Flat f] [QuasiCompact f] in
/-- On an open subset of the neighbourhood of `v`, the morphism to the scheme of `v` lies over
`S`. -/
lemma homOfLE_comp_proj_comp_base_hom (v : D.over.left) {Z : D.over.left.Opens}
    (hle : Z ≤ C.opens v) :
    D.over.left.homOfLE hle ≫ (C.chart v).proj ≫ (C.chart v).base.hom =
      Z.ι ≫ D.over.hom ≫ f := by
  rw [← (C.chart v).isPullback.w]
  change D.over.left.homOfLE hle ≫ ((C.opens v).ι ≫ D.over.hom) ≫ f = Z.ι ≫ D.over.hom ≫ f
  rw [← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι, Category.assoc]

/-- The overlap of the scheme of `v` with itself is the whole scheme. -/
lemma overlap_self (v : D.over.left) : C.overlap v v = ⊤ :=
  ((C.chart v).eq_shrinkOpens (C.invariant_inf v v)
    (by rw [Scheme.Hom.preimage_top, inf_idem, Scheme.Opens.ι_preimage_self])).symm

/-- Morphisms from the schemes of `v` and `w` agree on the intersection of the neighbourhoods if and
only if they are compatible with `t`. -/
private lemma homOfLE_comp_proj_eq_iff (v w : D.over.left) {T : Scheme.{u}}
    (k : (C.chart v).base.left ⟶ T) (k' : (C.chart w).base.left ⟶ T) :
    D.over.left.homOfLE (inf_le_left : C.opens v ⊓ C.opens w ≤ C.opens v) ≫
        (C.chart v).proj ≫ k =
      D.over.left.homOfLE (inf_le_right : C.opens v ⊓ C.opens w ≤ C.opens w) ≫
        (C.chart w).proj ≫ k' ↔
    (C.overlap v w).ι ≫ k = C.t v w ≫ (C.overlap w v).ι ≫ k' := by
  rw [← cancel_epi (C.interChart v w).proj, ← Category.assoc, ← Category.assoc,
    ← C.interChart_proj_comp_ι, ← Category.assoc, ← Category.assoc,
    ← C.interChart_proj_comp_t_comp_ι, Category.assoc, Category.assoc]
  simp only [Category.assoc]

/-- The isomorphisms `t` lie over `S`. -/
lemma t_over (v w : D.over.left) :
    C.t v w ≫ (C.overlap w v).ι ≫ (C.chart w).base.hom =
      (C.overlap v w).ι ≫ (C.chart v).base.hom :=
  ((C.homOfLE_comp_proj_eq_iff v w _ _).mp (by
    rw [C.homOfLE_comp_proj_comp_base_hom v inf_le_left,
      C.homOfLE_comp_proj_comp_base_hom w inf_le_right])).symm

/-- The isomorphism `t` for `v` and `v` is the identity. -/
lemma t_self (v : D.over.left) : C.t v v = 𝟙 _ := by
  refine (cancel_mono (C.overlap v v).ι).mp ?_
  refine (cancel_epi (C.interChart v v).proj).mp ?_
  rw [Category.id_comp]
  rw [C.interChart_proj_comp_t_comp_ι v v, C.interChart_proj_comp_ι v v]

/-- The intersection of two overlaps in the scheme of `v` corresponds to the intersection of the
three neighbourhoods. -/
lemma overlap_inf (v w x : D.over.left) :
    C.overlap v w ⊓ C.overlap v x = (C.chart v).shrinkOpens (C.invariant_inf₃ v w x) := by
  refine (C.chart v).eq_shrinkOpens (C.invariant_inf₃ v w x) ?_
  have h : (C.opens v ⊓ C.opens w) ⊓ (C.opens v ⊓ C.opens x) =
      C.opens v ⊓ C.opens w ⊓ C.opens x := by
    rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [Scheme.Hom.preimage_inf]
  simp only [overlap, Descended.proj_preimage_shrinkOpens]
  rw [← Scheme.Hom.preimage_inf, h]

/-! ### The transition morphisms on triple overlaps -/

/-- The open subscheme of the scheme of `v` that descends the restriction to the intersection of the
neighbourhoods of `v`, `w` and `x`. -/
@[implicit_reducible]
def tripleChart (v w x : D.over.left) :
    (D.restrictOpen (C.opens v ⊓ C.opens w ⊓ C.opens x)
      (C.invariant_inf₃ v w x)).Descended :=
  (C.chart v).shrink (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_left)

/-- The open subscheme of the scheme of `w` that descends the restriction to the intersection of the
neighbourhoods of `v`, `w` and `x`. -/
@[implicit_reducible]
def tripleChart' (v w x : D.over.left) :
    (D.restrictOpen (C.opens v ⊓ C.opens w ⊓ C.opens x)
      (C.invariant_inf₃ v w x)).Descended :=
  (C.chart w).shrink (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_right)

/-- The isomorphism between `tripleChart` and `tripleChart'`. -/
@[implicit_reducible]
def tripleCompare (v w x : D.over.left) :
    ((C.chart v).shrinkOpens (C.invariant_inf₃ v w x)).toScheme ⟶
      ((C.chart w).shrinkOpens (C.invariant_inf₃ v w x)).toScheme :=
  (C.tripleChart v w x).compare (C.tripleChart' v w x)

/-- The isomorphism `tripleCompare` is compatible with the morphisms from the intersection of the
neighbourhoods. -/
@[reassoc]
lemma shrinkProj_comp_tripleCompare (v w x : D.over.left) :
    (C.chart v).shrinkProj (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_left) ≫
        C.tripleCompare v w x =
      (C.chart w).shrinkProj (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_right) :=
  (C.tripleChart v w x).proj_comp_compare (C.tripleChart' v w x)

/-- The morphism from the intersection of three neighbourhoods to the intersection of the overlaps
in the scheme of `v`. -/
@[implicit_reducible]
def tripleProj (v w x : D.over.left) :
    (C.opens v ⊓ C.opens w ⊓ C.opens x).toScheme ⟶
      (C.overlap v w ⊓ C.overlap v x).toScheme :=
  (C.chart v).shrinkProj (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_left) ≫
    ((C.chart v).base.left.isoOfEq (C.overlap_inf v w x)).inv

/-- The morphism `tripleProj` as a composite. -/
lemma tripleProj_eq (v w x : D.over.left) :
    C.tripleProj v w x =
      (C.chart v).shrinkProj (C.invariant_inf₃ v w x) (le_trans inf_le_left inf_le_left) ≫
        ((C.chart v).base.left.isoOfEq (C.overlap_inf v w x)).inv := rfl

/-- The morphism `tripleProj` is an epimorphism. -/
instance epi_tripleProj (v w x : D.over.left) : Epi (C.tripleProj v w x) := epi_comp _ _

/-- The morphism `tripleProj` is the restriction of the morphism from the neighbourhood of `v`. -/
lemma tripleProj_comp_ι (v w x : D.over.left) :
    C.tripleProj v w x ≫ (C.overlap v w ⊓ C.overlap v x).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_left : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens v) ≫
        (C.chart v).proj := by
  rw [tripleProj_eq, Category.assoc, Scheme.isoOfEq_inv_ι]
  exact (C.chart v).shrinkProj_comp_ι _ _

/-- The morphism `tripleProj` is the restriction of the morphism to `interChart`. -/
lemma tripleProj_comp_homOfLE (v w x : D.over.left) :
    C.tripleProj v w x ≫ (C.chart v).base.left.homOfLE
        (inf_le_left : C.overlap v w ⊓ C.overlap v x ≤ C.overlap v w) =
      D.over.left.homOfLE
          (inf_le_left : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens v ⊓ C.opens w) ≫
        (C.interChart v w).proj := by
  refine (cancel_mono (C.overlap v w).ι).mp ?_
  have hL : (C.tripleProj v w x ≫ (C.chart v).base.left.homOfLE
        (inf_le_left : C.overlap v w ⊓ C.overlap v x ≤ C.overlap v w)) ≫ (C.overlap v w).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_left : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens v) ≫
        (C.chart v).proj := by
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact C.tripleProj_comp_ι v w x
  have hR : (D.over.left.homOfLE
        (inf_le_left : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens v ⊓ C.opens w) ≫
          (C.interChart v w).proj) ≫ (C.overlap v w).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_left : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens v) ≫
        (C.chart v).proj := by
    rw [Category.assoc, C.interChart_proj_comp_ι v w, ← Category.assoc,
      Scheme.homOfLE_homOfLE]
  exact hL.trans hR.symm

/-- The isomorphism between the intersections of the overlaps in the schemes of `v` and `w`. -/
@[implicit_reducible]
def t' (v w x : D.over.left) :
    (C.overlap v w ⊓ C.overlap v x).toScheme ⟶ (C.overlap w x ⊓ C.overlap w v).toScheme :=
  ((C.chart v).base.left.isoOfEq (C.overlap_inf v w x)).hom ≫ C.tripleCompare v w x ≫
    ((C.chart w).base.left.isoOfEq
      (((C.chart w).shrinkOpens_congr (C.invariant_inf₃ v w x) (C.invariant_inf₃ w x v)
          (inf_rotate (C.opens v) (C.opens w) (C.opens x))).trans (C.overlap_inf w x v).symm)).hom

/-- The isomorphism `t'` as a composite. -/
lemma t'_eq (v w x : D.over.left) :
    C.t' v w x = ((C.chart v).base.left.isoOfEq (C.overlap_inf v w x)).hom ≫
      C.tripleCompare v w x ≫ ((C.chart w).base.left.isoOfEq
        (((C.chart w).shrinkOpens_congr (C.invariant_inf₃ v w x) (C.invariant_inf₃ w x v)
            (inf_rotate (C.opens v) (C.opens w) (C.opens x))).trans
          (C.overlap_inf w x v).symm)).hom := rfl

/-- The isomorphism `t'` is compatible with the morphisms `tripleProj`. -/
lemma tripleProj_comp_t' (v w x : D.over.left) :
    C.tripleProj v w x ≫ C.t' v w x =
      (D.over.left.isoOfEq (inf_rotate (C.opens v) (C.opens w) (C.opens x))).hom ≫
        C.tripleProj w x v := by
  refine (cancel_mono (C.overlap w x ⊓ C.overlap w v).ι).mp ?_
  have hL : (C.tripleProj v w x ≫ C.t' v w x) ≫ (C.overlap w x ⊓ C.overlap w v).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_right : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens w) ≫
        (C.chart w).proj := by
    rw [tripleProj_eq, t'_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.isoOfEq_hom_ι,
      shrinkProj_comp_tripleCompare_assoc]
    exact (C.chart w).shrinkProj_comp_ι _ _
  have hR : ((D.over.left.isoOfEq (inf_rotate (C.opens v) (C.opens w) (C.opens x))).hom ≫
        C.tripleProj w x v) ≫
      (C.overlap w x ⊓ C.overlap w v).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_right : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens w) ≫
        (C.chart w).proj := by
    rw [Category.assoc, C.tripleProj_comp_ι w x v, Scheme.isoOfEq_hom, ← Category.assoc,
      Scheme.homOfLE_homOfLE]
  exact hL.trans hR.symm

/-- The isomorphism `t'` is the restriction of `t`. -/
lemma t'_fac (v w x : D.over.left) :
    C.t' v w x ≫ (C.chart w).base.left.homOfLE
        (inf_le_right : C.overlap w x ⊓ C.overlap w v ≤ C.overlap w v) =
      (C.chart v).base.left.homOfLE
        (inf_le_left : C.overlap v w ⊓ C.overlap v x ≤ C.overlap v w) ≫ C.t v w := by
  refine (cancel_mono (C.overlap w v).ι).mp ?_
  refine (cancel_epi (C.tripleProj v w x)).mp ?_
  have hL : C.tripleProj v w x ≫ (C.t' v w x ≫ (C.chart w).base.left.homOfLE
        (inf_le_right : C.overlap w x ⊓ C.overlap w v ≤ C.overlap w v)) ≫
        (C.overlap w v).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_right : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens w) ≫
        (C.chart w).proj := by
    rw [Category.assoc, Scheme.homOfLE_ι, ← Category.assoc, C.tripleProj_comp_t' v w x,
      Category.assoc, C.tripleProj_comp_ι w x v, Scheme.isoOfEq_hom, ← Category.assoc,
      Scheme.homOfLE_homOfLE]
  have hR : C.tripleProj v w x ≫ ((C.chart v).base.left.homOfLE
        (inf_le_left : C.overlap v w ⊓ C.overlap v x ≤ C.overlap v w) ≫ C.t v w) ≫
        (C.overlap w v).ι =
      D.over.left.homOfLE
          (le_trans inf_le_left inf_le_right : C.opens v ⊓ C.opens w ⊓ C.opens x ≤ C.opens w) ≫
        (C.chart w).proj := by
    rw [Category.assoc, ← Category.assoc (C.tripleProj v w x),
      C.tripleProj_comp_homOfLE v w x, Category.assoc, C.interChart_proj_comp_t_comp_ι v w,
      ← Category.assoc, Scheme.homOfLE_homOfLE]
  exact hL.trans hR.symm

/-- The isomorphisms `t'` satisfy the cocycle condition. -/
lemma cocycle (v w x : D.over.left) :
    C.t' v w x ≫ C.t' w x v ≫ C.t' x v w = 𝟙 _ := by
  refine (cancel_epi (C.tripleProj v w x)).mp ?_
  rw [Category.comp_id, ← Category.assoc, C.tripleProj_comp_t' v w x, Category.assoc,
    ← Category.assoc (C.tripleProj w x v), C.tripleProj_comp_t' w x v, Category.assoc,
    C.tripleProj_comp_t' x v w]
  simp only [Scheme.isoOfEq_hom]
  rw [← Category.assoc, Scheme.homOfLE_homOfLE, ← Category.assoc, Scheme.homOfLE_homOfLE]
  simp

/-! ### Glueing the charts -/

/-- The glueing datum over `S` of the schemes of the family with the isomorphisms `t`. -/
@[implicit_reducible]
def glueData : Scheme.GlueDataOverBase S where
  J := D.over.left
  obj v := (C.chart v).base.left
  proj v := (C.chart v).base.hom
  overlap := C.overlap
  overlap_self := C.overlap_self
  t := C.t
  t_over := C.t_over
  t_self := C.t_self
  t' := C.t'
  t'_fac := C.t'_fac
  cocycle := C.cocycle

/-- The schemes of `glueData`. -/
@[simp]
lemma glueData_obj (v : D.over.left) : C.glueData.obj v = (C.chart v).base.left := rfl

/-- The morphisms to `S` of `glueData`. -/
@[simp]
lemma glueData_proj (v : D.over.left) : C.glueData.proj v = (C.chart v).base.hom := rfl

/-- The overlaps of `glueData`. -/
@[simp]
lemma glueData_overlap (v w : D.over.left) : C.glueData.overlap v w = C.overlap v w := rfl

/-- The isomorphisms of `glueData`. -/
@[simp]
lemma glueData_t (v w : D.over.left) : C.glueData.t v w = C.t v w := rfl

/-- The inclusions in the glued scheme are compatible with `t`. -/
lemma t_comp_ι_comp_gluedι (v w : D.over.left) :
    C.t v w ≫ (C.overlap w v).ι ≫ C.glueData.ι w = (C.overlap v w).ι ≫ C.glueData.ι v :=
  C.glueData.t_ι v w

/-- The morphisms to the glued scheme agree on the intersection of two neighbourhoods. -/
lemma homOfLE_comp_proj_comp_gluedι (v w : D.over.left) :
    D.over.left.homOfLE (inf_le_left : C.opens v ⊓ C.opens w ≤ C.opens v) ≫
        (C.chart v).proj ≫ C.glueData.ι v =
      D.over.left.homOfLE (inf_le_right : C.opens v ⊓ C.opens w ≤ C.opens w) ≫
        (C.chart w).proj ≫ C.glueData.ι w :=
  (C.homOfLE_comp_proj_eq_iff v w _ _).mpr (C.t_comp_ι_comp_gluedι v w).symm

end ChartFamily

/-- A `ChartFamily` as a `GluedChartFamily` with the glueing datum `glueData`. -/
def ChartFamily.toGluedChartFamily [Surjective f] [Flat f] [QuasiCompact f]
    {D : DescentDatum f} (C : D.ChartFamily) : D.GluedChartFamily where
  glue := C.glueData
  opens := C.opens
  isOpenCover := C.isOpenCover
  invariant := C.invariant
  proj v := (C.chart v).proj
  isPullback v := (C.chart v).isPullback
  proj_invariant v := (C.chart v).proj_invariant
  proj_comp_ι := C.homOfLE_comp_proj_comp_gluedι
  proj_preimage_overlap v w := by
    change (C.chart v).proj ⁻¹ᵁ C.overlap v w = _
    rw [ChartFamily.overlap, (C.chart v).proj_preimage_shrinkOpens (C.invariant_inf v w),
      Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

/-- A descent datum with a `ChartFamily` is effective. -/
theorem isEffective_of_chartFamily [Surjective f] [Flat f] [QuasiCompact f]
    {D : DescentDatum f} (C : D.ChartFamily) : D.IsEffective :=
  C.toGluedChartFamily.descended.isEffective

/-- Let `f : X ⟶ S` be a surjective, flat and quasi-compact morphism of schemes and `(V, φ)` a
descent datum relative to `f`. If every point of `V` has an invariant open neighbourhood on which
the restriction of the datum is effective, then the datum is effective. -/
@[stacks 0AP4, sga "1 VIII 7.2" "local eff ⇒ effective"]
theorem isEffective_of_forall_exists_restrictOpen {S X : Scheme.{u}} {f : X ⟶ S}
    [Surjective f] [Flat f] [QuasiCompact f] (D : DescentDatum f)
    (h : ∀ v : D.over.left, ∃ (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W),
      v ∈ W ∧ DescentData.IsEffective (D.restrictOpen W hW)) :
    DescentData.IsEffective D := by
  choose W hW hmem heff using h
  exact isEffective_of_chartFamily
    { opens := W
      invariant := hW
      chart := fun v ↦ (nonempty_descended_of_isEffective (heff v)).some
      mem := hmem }

end DescentDatum

end AlgebraicGeometry
