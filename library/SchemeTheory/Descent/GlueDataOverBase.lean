/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/GlueDataOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Gluing schemes over a base along open subschemes

Let $S$ be a scheme. Schemes $X_i$ over $S$ with opens $X_{ij} \subseteq X_i$, where $X_{ii} = X_i$,
and isomorphisms $X_{ij} \cong X_{ji}$ over $S$ that satisfy the cocycle condition glue to a scheme
$X$ over $S$. Each $X_i$ is an open subscheme of $X$, and $X_{ij} = X_i \cap X_j$.

## Main definitions

* `AlgebraicGeometry.Scheme.GlueDataOverBase`: the gluing datum.
* `AlgebraicGeometry.Scheme.GlueDataOverBase.glued` and
  `AlgebraicGeometry.Scheme.GlueDataOverBase.ι`: the glued scheme and its charts.
* `AlgebraicGeometry.Scheme.GlueDataOverBase.toBase`: the structure morphism to `S`.

## Main results

* `AlgebraicGeometry.Scheme.GlueDataOverBase.ι_toBase`: the structure morphism restricts to the
  given ones.
* `AlgebraicGeometry.Scheme.GlueDataOverBase.preimage_opensRange_ι`: the overlaps are the
  intersections of the charts.

## References

* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
* [Stacks Project, Tag 01JB](https://stacks.math.columbia.edu/tag/01JB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- A gluing datum of schemes over `S`: schemes `obj i` over `S`, opens `overlap i j` of `obj i`
with `overlap i i = ⊤`, and isomorphisms `overlap i j ≅ overlap j i` over `S` that satisfy the
cocycle condition. -/
structure GlueDataOverBase (S : Scheme.{u}) where
  /-- The index type of the family of pieces. -/
  J : Type u
  /-- The `i`-th piece. -/
  obj : J → Scheme.{u}
  /-- The structure morphism of the `i`-th piece. -/
  proj : ∀ i, obj i ⟶ S
  /-- The part of the `i`-th piece that is glued to the `j`-th piece. -/
  overlap : ∀ i, J → (obj i).Opens
  /-- A piece is glued to itself along the whole of itself. -/
  overlap_self : ∀ i, overlap i i = ⊤
  /-- The transition isomorphism from the `(i, j)`-th overlap to the `(j, i)`-th one. -/
  t : ∀ i j, (overlap i j).toScheme ⟶ (overlap j i).toScheme
  /-- The transitions are morphisms over the base. -/
  t_over : ∀ i j, t i j ≫ (overlap j i).ι ≫ proj j = (overlap i j).ι ≫ proj i
  /-- The transition from a piece to itself is the identity. -/
  t_self : ∀ i, t i i = 𝟙 _
  /-- The transition isomorphism on triple overlaps. -/
  t' : ∀ i j k, (overlap i j ⊓ overlap i k).toScheme ⟶ (overlap j k ⊓ overlap j i).toScheme
  /-- On triple overlaps the transition isomorphism restricts the one on double overlaps. -/
  t'_fac : ∀ i j k, t' i j k ≫ (obj j).homOfLE inf_le_right =
    (obj i).homOfLE inf_le_left ≫ t i j
  /-- The cocycle condition. -/
  cocycle : ∀ i j k, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _

namespace GlueDataOverBase

variable {S : Scheme.{u}} (D : GlueDataOverBase S)

/-- The inclusion of the self-overlap of a piece is an isomorphism. -/
instance isIso_overlap_self_ι (i : D.J) : IsIso (D.overlap i i).ι :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| by
    rw [Opens.opensRange_ι, D.overlap_self]

/-- The intersection of two overlaps in a piece is the fibre product of their inclusions. -/
def overlapPullbackIso (i j k : D.J) :
    (D.overlap i j ⊓ D.overlap i k).toScheme ≅ pullback (D.overlap i j).ι (D.overlap i k).ι :=
  (isPullback_opens_inf (D.overlap i j) (D.overlap i k)).isoPullback

/-- Under `overlapPullbackIso`, the inclusion into the first overlap is the first projection. -/
@[reassoc (attr := simp)]
lemma overlapPullbackIso_inv_fst (i j k : D.J) :
    (D.overlapPullbackIso i j k).inv ≫ (D.obj i).homOfLE inf_le_left =
      pullback.fst (D.overlap i j).ι (D.overlap i k).ι :=
  (isPullback_opens_inf (D.overlap i j) (D.overlap i k)).isoPullback_inv_fst

/-- Under `overlapPullbackIso`, the second projection is the inclusion into the second overlap. -/
@[reassoc (attr := simp)]
lemma overlapPullbackIso_hom_snd (i j k : D.J) :
    (D.overlapPullbackIso i j k).hom ≫ pullback.snd (D.overlap i j).ι (D.overlap i k).ι =
      (D.obj i).homOfLE inf_le_right :=
  (isPullback_opens_inf (D.overlap i j) (D.overlap i k)).isoPullback_hom_snd

/-- The gluing datum of schemes underlying a gluing datum over a base. -/
@[implicit_reducible] def toGlueData : Scheme.GlueData.{u} where
  J := D.J
  U := D.obj
  V ij := (D.overlap ij.1 ij.2).toScheme
  f i j := (D.overlap i j).ι
  f_id i := D.isIso_overlap_self_ι i
  t := D.t
  t_id := D.t_self
  t' i j k :=
    (D.overlapPullbackIso i j k).inv ≫ D.t' i j k ≫ (D.overlapPullbackIso j k i).hom
  t_fac i j k := by
    rw [Category.assoc, Category.assoc, D.overlapPullbackIso_hom_snd, D.t'_fac,
      ← Category.assoc, D.overlapPullbackIso_inv_fst]
  cocycle i j k := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (D.t' j k i), ← Category.assoc (D.t' i j k), D.cocycle i j k,
      Category.id_comp, Iso.inv_hom_id]
  f_open i j := inferInstance

/-- The scheme glued from the pieces of a gluing datum over a base. -/
abbrev glued : Scheme.{u} := D.toGlueData.glued

/-- The `i`-th chart of the glued scheme. -/
abbrev ι (i : D.J) : D.obj i ⟶ D.glued := D.toGlueData.ι i

/-- The charts of the glued scheme cover it. -/
lemma ι_jointly_surjective (x : D.glued) : ∃ (i : D.J) (y : D.obj i), D.ι i y = x :=
  D.toGlueData.ι_jointly_surjective x

/-- The transition morphisms are isomorphisms. -/
instance isIso_t (i j : D.J) : IsIso (D.t i j) := D.toGlueData.t_isIso i j

/-- The charts of the glued scheme are compatible with the transition morphisms. -/
@[reassoc]
lemma t_ι (i j : D.J) : D.t i j ≫ (D.overlap j i).ι ≫ D.ι j = (D.overlap i j).ι ≫ D.ι i :=
  D.toGlueData.glue_condition i j

/-- The structure morphism of the glued scheme to `S`. -/
def toBase : D.glued ⟶ S :=
  Multicoequalizer.desc D.toGlueData.diagram S D.proj <| by
    rintro ⟨i, j⟩
    change (D.overlap i j).ι ≫ D.proj i = D.t i j ≫ (D.overlap j i).ι ≫ D.proj j
    exact (D.t_over i j).symm

/-- The structure morphism of the glued scheme restricts on the `i`-th chart to that of the `i`-th
piece. -/
@[reassoc (attr := simp)]
lemma ι_toBase (i : D.J) : D.ι i ≫ D.toBase = D.proj i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The overlap `overlap i j` is the fibre product of the `i`-th and the `j`-th chart. -/
lemma isPullback_ι (i j : D.J) :
    IsPullback (D.overlap i j).ι (D.t i j ≫ (D.overlap j i).ι) (D.ι i) (D.ι j) :=
  IsPullback.of_isLimit (D.toGlueData.vPullbackConeIsLimit i j)

/-- The part of the `i`-th piece in the `j`-th chart is `overlap i j`. -/
lemma preimage_opensRange_ι (i j : D.J) : D.ι i ⁻¹ᵁ (D.ι j).opensRange = D.overlap i j := by
  have hcomp : ((D.isPullback_ι i j).isoPullback.hom ≫
      pullback.fst (D.ι i) (D.ι j)).opensRange = D.ι i ⁻¹ᵁ (D.ι j).opensRange := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]
  rw [← hcomp]
  refine TopologicalSpace.Opens.ext ?_
  rw [Scheme.Hom.coe_opensRange, (D.isPullback_ι i j).isoPullback_hom_fst,
    Scheme.Opens.range_ι]

end GlueDataOverBase

end AlgebraicGeometry.Scheme
