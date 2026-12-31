/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IteratedBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic

/-!
# Iterated base change

Let `S₂ ⟶ S₁ ⟶ S` be morphisms whose composite is isomorphic over `S` to `T ⟶ S`. For a scheme `X`
over `S`, the base change of `X ×_S S₁` to `S₂` is `X ×_S T`. A morphism `Y ⟶ X` over `S` induces a
morphism of the base changes, which is a closed immersion if `Y ⟶ X` is.

## Main definitions

* `DCAG.IteratedBaseChange.iso`: the isomorphism `(X ×_S S₁) ×_{S₁} S₂ ≅ X ×_S T`.
* `DCAG.IteratedBaseChange.sourceMap`: the morphism `Y ×_S T ⟶ X ×_S T`.

## Main results

* `DCAG.IteratedBaseChange.isClosedImmersion_sourceMap`
* `DCAG.IteratedBaseChange.ker_ι_le_ker_of_range_le`: the kernel of a morphism with image in an open
  contains the kernel of the inclusion of the open.

## References

* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.IteratedBaseChange

variable {X S S₁ S₂ T : Scheme.{u}}

/-- The isomorphism `(X ×_S S₁) ×_{S₁} S₂ ≅ X ×_S T`, for `T` isomorphic to `S₂` over `S`. -/
public def iso (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (d : T ⟶ S)
    (e : Over.mk (c ≫ b) ≅ Over.mk d) :
    Limits.pullback (pullback.snd f b) c ≅ Limits.pullback f d :=
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  pullbackLeftPullbackSndIso f b c ≪≫
    asIso (pullback.map f (c ≫ b) f d (𝟙 X) e.hom.left (𝟙 S) (by simp)
      (by simpa using e.hom.w.symm))

/-- The isomorphism `iso f b c d e` is compatible with the projections to `X`. -/
public lemma iso_hom_fst (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (d : T ⟶ S)
    (e : Over.mk (c ≫ b) ≅ Over.mk d) :
    (iso f b c d e).hom ≫ pullback.fst f d =
      pullback.fst (pullback.snd f b) c ≫ pullback.fst f b := by
  rw [iso, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map, pullback.lift_fst,
    Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]

/-- The isomorphism `iso f b c d e` is compatible with the projections to `S₂` and `T`. -/
public lemma iso_hom_snd (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (d : T ⟶ S)
    (e : Over.mk (c ≫ b) ≅ Over.mk d) :
    (iso f b c d e).hom ≫ pullback.snd f d =
      pullback.snd (pullback.snd f b) c ≫ e.hom.left := by
  rw [iso, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map, pullback.lift_snd,
    ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd]

variable {Y : Scheme.{u}}

/-- The morphism `Y ×_S T ⟶ X ×_S T` induced by a morphism `i : Y ⟶ X` over `S`. -/
public def sourceMap (i : Y ⟶ X) (f : X ⟶ S) (b : T ⟶ S) :
    Limits.pullback (i ≫ f) b ⟶ Limits.pullback f b :=
  pullback.lift (pullback.fst (i ≫ f) b ≫ i) (pullback.snd (i ≫ f) b)
    (by rw [Category.assoc]; exact pullback.condition)

/-- The morphism `sourceMap i f b` lies over `i`. -/
@[simp]
public lemma sourceMap_fst (i : Y ⟶ X) (f : X ⟶ S) (b : T ⟶ S) :
    sourceMap i f b ≫ pullback.fst f b = pullback.fst (i ≫ f) b ≫ i :=
  pullback.lift_fst _ _ _

/-- The morphism `sourceMap i f b` lies over `T`. -/
@[simp]
public lemma sourceMap_snd (i : Y ⟶ X) (f : X ⟶ S) (b : T ⟶ S) :
    sourceMap i f b ≫ pullback.snd f b = pullback.snd (i ≫ f) b :=
  pullback.lift_snd _ _ _

/-- If `i` is a closed immersion, then so is `sourceMap i f b`. -/
public instance isClosedImmersion_sourceMap (i : Y ⟶ X) (f : X ⟶ S) (b : T ⟶ S)
    [IsClosedImmersion i] : IsClosedImmersion (sourceMap i f b) := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  simpa only [pullback.map, Category.comp_id, sourceMap] using
    MorphismProperty.pullbackMap (P := @IsClosedImmersion) (f := i ≫ f) (g := b) (f' := f)
      (g' := b) (i₁ := i) (i₂ := 𝟙 T) inferInstance inferInstance rfl (Category.id_comp b).symm

/-- If the image of `f` lies in an open `V`, then the kernel of the inclusion of `V` is contained in
the kernel of `f`. -/
public lemma ker_ι_le_ker_of_range_le (V : X.Opens) (f : Y ⟶ X)
    (hf : Set.range f.base ⊆ V) : V.ι.ker ≤ f.ker := by
  have hl : IsOpenImmersion.lift V.ι f (by simpa using hf) ≫ V.ι = f :=
    IsOpenImmersion.lift_fac V.ι f _
  rw [← hl]
  exact Scheme.Hom.le_ker_comp _ _

end DCAG.IteratedBaseChange

end
