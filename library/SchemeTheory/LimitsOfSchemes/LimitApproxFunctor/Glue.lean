/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/GlueOverlap.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Schemes.NoetherianApproximation.GluePair

/-!
# Functoriality of glueing two schemes along a common open subscheme

Morphisms `W ⟶ W'`, `X ⟶ X'`, `Y ⟶ Y'` compatible with open immersions `X ⟵ W ⟶ Y` and
`X' ⟵ W' ⟶ Y'` induce a morphism of the glueings. It is affine if the two outer ones are and `W` is
the inverse image of `W'` in both.

## Main definitions

* `AlgebraicGeometry.Scheme.gluePairMap`: the morphism.

## Main results

* `AlgebraicGeometry.Scheme.isAffineHom_gluePairMap`: affineness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace Scheme

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- Points of two distinct outer objects of the glueing diagram that become equal in the colimit
come from a point of the centre. -/
private lemma exists_map_init_eq_of_ι_eq_ι {i j : WalkingPair} (hij : i ≠ j) {x y}
    (h : colimit.ι (gluePairDiagram f g) (some i) x = colimit.ι (gluePairDiagram f g) (some j) y) :
    ∃ z, (gluePairDiagram f g).map (WidePushoutShape.Hom.init i) z = x := by
  obtain ⟨k, fi, fj, z, hzi, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (gluePairDiagram f g)).mp h
  match k, fi, fj with
  | none, WidePushoutShape.Hom.init _, _ => exact ⟨z, hzi⟩
  | some _, fi, fj => cases fi; cases fj; exact (hij rfl).elim

/-- The inverse image of the first leg of a glueing under the second is the image of `g`. -/
lemma preimage_opensRange_gluePairInl :
    gluePairInr f g ⁻¹ᵁ (gluePairInl f g).opensRange = g.opensRange := by
  apply Opens.ext
  apply Set.Subset.antisymm
  · rintro x ⟨y, hxy⟩
    exact exists_map_init_eq_of_ι_eq_ι f g (by simp) hxy.symm
  · rintro x ⟨z, rfl⟩
    exact ⟨f z, by rw [← Scheme.Hom.comp_apply, gluePair_condition, Scheme.Hom.comp_apply]⟩

/-- The inverse image of the second leg of a glueing under the first is the image of `f`. -/
lemma preimage_opensRange_gluePairInr :
    gluePairInl f g ⁻¹ᵁ (gluePairInr f g).opensRange = f.opensRange := by
  apply Opens.ext
  apply Set.Subset.antisymm
  · rintro x ⟨y, hxy⟩
    exact exists_map_init_eq_of_ι_eq_ι f g (by simp) hxy.symm
  · rintro x ⟨z, rfl⟩
    exact ⟨g z, by rw [← Scheme.Hom.comp_apply, ← gluePair_condition, Scheme.Hom.comp_apply]⟩

end Scheme

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

section Points

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- A point of the first leg of a glueing equals one of the second leg if and only if both come from
a point of the common open subscheme. -/
lemma gluePairInl_eq_gluePairInr_iff {p : X} {q : Y} :
    gluePairInl f g p = gluePairInr f g q ↔ ∃ z : W, f z = p ∧ g z = q := by
  rw [IsLocallyDirected.ι_eq_ι_iff]
  constructor
  · rintro ⟨k, fi, fj, z, hzi, hzj⟩
    cases fi <;> cases fj
    exact ⟨z, hzi, hzj⟩
  · rintro ⟨z, hz₁, hz₂⟩
    exact ⟨none, WidePushoutShape.Hom.init WalkingPair.left,
      WidePushoutShape.Hom.init WalkingPair.right, z, hz₁, hz₂⟩

end Points

section Map

variable {W X Y W' X' Y' : Scheme.{u}} {f : W ⟶ X} {g : W ⟶ Y} {f' : W' ⟶ X'} {g' : W' ⟶ Y'}
  [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion f'] [IsOpenImmersion g']
  (w : W ⟶ W') (x : X ⟶ X') (y : Y ⟶ Y')

/-- The morphism of glueings induced by morphisms commuting with the two pairs of open
immersions. -/
noncomputable def gluePairMap (hx : f ≫ x = w ≫ f') (hy : g ≫ y = w ≫ g') :
    gluePair f g ⟶ gluePair f' g' :=
  gluePairDesc f g (x ≫ gluePairInl f' g') (y ≫ gluePairInr f' g') <| by
    rw [reassoc_of% hx, reassoc_of% hy, gluePair_condition]

variable (hx : f ≫ x = w ≫ f') (hy : g ≫ y = w ≫ g')

/-- The induced morphism of glueings restricts to the given morphism on the first legs. -/
@[reassoc (attr := simp)]
lemma gluePairInl_gluePairMap :
    gluePairInl f g ≫ gluePairMap w x y hx hy = x ≫ gluePairInl f' g' :=
  gluePairInl_desc _ _ _ _ _

/-- The induced morphism of glueings restricts to the given morphism on the second legs. -/
@[reassoc (attr := simp)]
lemma gluePairInr_gluePairMap :
    gluePairInr f g ≫ gluePairMap w x y hx hy = y ≫ gluePairInr f' g' :=
  gluePairInr_desc _ _ _ _ _

/-- The induced morphism of glueings sends the image of a point `p` of the first leg to the image of
`x p`. -/
lemma gluePairInl_gluePairMap_apply (p : X) :
    gluePairMap w x y hx hy (gluePairInl f g p) = gluePairInl f' g' (x p) := by
  rw [← Scheme.Hom.comp_apply, gluePairInl_gluePairMap, Scheme.Hom.comp_apply]

/-- The induced morphism of glueings sends the image of a point `q` of the second leg to the image
of `y q`. -/
lemma gluePairInr_gluePairMap_apply (q : Y) :
    gluePairMap w x y hx hy (gluePairInr f g q) = gluePairInr f' g' (y q) := by
  rw [← Scheme.Hom.comp_apply, gluePairInr_gluePairMap, Scheme.Hom.comp_apply]

/-- If `y ⁻¹ᵁ U` is the image of `g` and the image of `q` under `φ` lies in the range of `a'`, then
`q` lies in the image of `g`. -/
private lemma exists_eq_of_apply_mem_opensRange {W B B' G G' A' : Scheme.{u}} {g : W ⟶ B}
    {U : B'.Opens} {y : B ⟶ B'} {b : B ⟶ G} {b' : B' ⟶ G'} {a' : A' ⟶ G'} [IsOpenImmersion a']
    [IsOpenImmersion g] (φ : G ⟶ G') (hU : y ⁻¹ᵁ U = g.opensRange)
    (hpre : ∀ r, b' r ∈ a'.opensRange → r ∈ U) (q : B) (hφ : φ (b q) = b' (y q))
    (h : φ (b q) ∈ a'.opensRange) : ∃ z, g z = q :=
  hU.le (show q ∈ y ⁻¹ᵁ U from hpre _ (hφ ▸ h))

/-- The first leg of the source glueing is the inverse image of that of the target if the common
open subscheme is the inverse image of the common open subscheme. -/
lemma preimage_opensRange_gluePairInl_gluePairMap
    (hg : y ⁻¹ᵁ g'.opensRange = g.opensRange) :
    gluePairMap w x y hx hy ⁻¹ᵁ (gluePairInl f' g').opensRange =
      (gluePairInl f g).opensRange := by
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := gluePair_jointly_surjective f g t
    · exact ⟨p, rfl⟩
    · obtain ⟨z, hz⟩ := exists_eq_of_apply_mem_opensRange (b := gluePairInr f g)
        (b' := gluePairInr f' g') (a' := gluePairInl f' g') _ hg
        (fun r hr ↦ (preimage_opensRange_gluePairInl f' g').le hr) q
        (gluePairInr_gluePairMap_apply w x y hx hy q) ht
      exact ⟨f z, ((gluePairInl_eq_gluePairInr_iff f g).mpr ⟨z, rfl, hz⟩).trans rfl⟩
  · obtain ⟨p, rfl⟩ := ht
    exact ⟨x p, (gluePairInl_gluePairMap_apply w x y hx hy p).symm⟩

/-- The second leg of the source glueing is the inverse image of that of the target if the common
open subscheme is the inverse image of the common open subscheme. -/
lemma preimage_opensRange_gluePairInr_gluePairMap
    (hf : x ⁻¹ᵁ f'.opensRange = f.opensRange) :
    gluePairMap w x y hx hy ⁻¹ᵁ (gluePairInr f' g').opensRange =
      (gluePairInr f g).opensRange := by
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := gluePair_jointly_surjective f g t
    · obtain ⟨z, hz⟩ := exists_eq_of_apply_mem_opensRange (b := gluePairInl f g)
        (b' := gluePairInl f' g') (a' := gluePairInr f' g') _ hf
        (fun r hr ↦ (preimage_opensRange_gluePairInr f' g').le hr) p
        (gluePairInl_gluePairMap_apply w x y hx hy p) ht
      exact ⟨g z, (((gluePairInl_eq_gluePairInr_iff f g).mpr ⟨z, hz, rfl⟩).symm).trans rfl⟩
    · exact ⟨q, rfl⟩
  · obtain ⟨q, rfl⟩ := ht
    exact ⟨y q, (gluePairInr_gluePairMap_apply w x y hx hy q).symm⟩

/-- The first legs form a cartesian square. -/
lemma isPullback_gluePairInl_gluePairMap (hg : y ⁻¹ᵁ g'.opensRange = g.opensRange) :
    IsPullback x (gluePairInl f g) (gluePairInl f' g') (gluePairMap w x y hx hy) :=
  IsOpenImmersion.isPullback _ _ _ _ (gluePairInl_gluePairMap w x y hx hy)
    (preimage_opensRange_gluePairInl_gluePairMap w x y hx hy hg)

/-- The second legs form a cartesian square. -/
lemma isPullback_gluePairInr_gluePairMap (hf : x ⁻¹ᵁ f'.opensRange = f.opensRange) :
    IsPullback y (gluePairInr f g) (gluePairInr f' g') (gluePairMap w x y hx hy) :=
  IsOpenImmersion.isPullback _ _ _ _ (gluePairInr_gluePairMap w x y hx hy)
    (preimage_opensRange_gluePairInr_gluePairMap w x y hx hy hf)

section Affine

attribute [local implicit_reducible] CategoryTheory.MorphismProperty
  AlgebraicGeometry.AffineTargetMorphismProperty

/-- The restriction of a morphism to the image of an open immersion is affine if its base change
along that open immersion is. -/
private lemma isAffineHom_morphismRestrict_of_isPullback {A B A' B' : Scheme.{u}} {m : A ⟶ B}
    {iB : B' ⟶ B} [IsOpenImmersion iB] {iA : A' ⟶ A} {m' : A' ⟶ B'}
    (h : IsPullback iA m' m iB) [IsAffineHom m'] : IsAffineHom (m ∣_ iB.opensRange) := by
  have : HasPullback m iB := h.hasPullback
  refine (MorphismProperty.arrow_mk_iso_iff (P := @IsAffineHom)
    (morphismRestrictOpensRange m iB)).mpr ?_
  rw [← h.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsAffineHom)]
  infer_instance

/-- A morphism of glueings is affine if its two legs are. -/
lemma isAffineHom_gluePairMap [IsAffineHom x] [IsAffineHom y]
    (hf : x ⁻¹ᵁ f'.opensRange = f.opensRange) (hg : y ⁻¹ᵁ g'.opensRange = g.opensRange) :
    IsAffineHom (gluePairMap w x y hx hy) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun b : Bool ↦ cond b (gluePairInl f' g').opensRange (gluePairInr f' g').opensRange)
    (iSup_bool_eq.trans (gluePair_opensRange_sup f' g')) fun b ↦ ?_
  cases b with
  | true =>
    exact isAffineHom_morphismRestrict_of_isPullback
      (isPullback_gluePairInl_gluePairMap w x y hx hy hg).flip
  | false =>
    exact isAffineHom_morphismRestrict_of_isPullback
      (isPullback_gluePairInr_gluePairMap w x y hx hy hf).flip

end Affine

end Map

section Identities

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- The morphism of glueings induced by identities is the identity. -/
@[simp]
lemma gluePairMap_id (hx : f ≫ 𝟙 X = 𝟙 W ≫ f) (hy : g ≫ 𝟙 Y = 𝟙 W ≫ g) :
    gluePairMap (𝟙 W) (𝟙 X) (𝟙 Y) hx hy = 𝟙 (gluePair f g) :=
  gluePair_hom_ext f g (by simp) (by simp)

end Identities

end AlgebraicGeometry.Scheme
