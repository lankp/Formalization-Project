/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated

/-!
# Quasi-separatedness from a quasi-separated étale chart

Let `F` be an algebraic space over a scheme `S`, and let `q : yoneda.obj U ⟶ F` be a surjective
étale chart with `U` quasi-separated.  If one of the projections `U ×_F U ⟶ U` is quasi-compact,
then `F` is quasi-separated over `S`.

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparatedOver_of_etaleAtlas_quasiCompact_projection`: the
  statement above.
* `CategoryTheory.IsPullback.of_snd_comp_isIso`: an isomorphism is moved from one side of a
  cartesian square to the other.

## References

* [Stacks Project, Tag 01KU](https://stacks.math.columbia.edu/tag/01KU)
* [Stacks Project, Tag 03GI](https://stacks.math.columbia.edu/tag/03GI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

/-- If `P = X ×_Z Y` with second projection `snd ≫ i`, where `i : Y' ⟶ Y` is an isomorphism, then
`P = X ×_Z Y'` with second projection `snd`. -/
theorem CategoryTheory.IsPullback.of_snd_comp_isIso {C : Type u} [Category.{v} C] {P X Y Y' Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Z} {i : Y' ⟶ Y} [IsIso i] {g : Y ⟶ Z}
    (h : IsPullback fst (snd ≫ i) f g) : IsPullback fst snd f (i ≫ g) :=
  h.of_iso (Iso.refl _) (Iso.refl _) (asIso i).symm (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The projections of a product `U ⨯ V` in the big fppf site of `S` are quasi-separated if the
schemes `U` and `V` are. -/
private theorem quasiSeparated_toScheme_map_prod (U V : BigFppfOver B S hS)
    (hU : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hV : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V)) :
    QuasiSeparated ((BigFppfOver.toScheme B S hS).map (prod.fst : U ⨯ V ⟶ U)) ∧
      QuasiSeparated ((BigFppfOver.toScheme B S hS).map (prod.snd : U ⨯ V ⟶ V)) := by
  have h := (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd U V)).map B.inclusion
  exact ⟨MorphismProperty.of_isPullback (P := @QuasiSeparated) h.flip
      (@QuasiSeparated.of_quasiSeparatedSpace _ _ _ hV),
    MorphismProperty.of_isPullback (P := @QuasiSeparated) h
      (@QuasiSeparated.of_quasiSeparatedSpace _ _ _ hU)⟩

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

/-- The chosen object which represents the kernel pair of a representable morphism `q` is the fibre
product of `q` with itself in presheaves. -/
def kernelPairYonedaIso {q : yoneda.obj U ⟶ F} (hq : yoneda.relativelyRepresentable q) :
    yoneda.obj (hq.pullback q) ≅ pullback q q :=
  (hq.isPullback' q).isoIsPullback _ _ (IsPullback.of_hasPullback q q)

/-- If the first projection of `yoneda.obj U ×_F yoneda.obj U` is representable with `P`, then the
first projection of the object which represents it has `P`. -/
theorem property_kernelPair_fst (P : MorphismProperty Scheme.{u}) {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q)
    (h : (MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS)))
      (pullback.fst q q)) :
    P ((BigFppfOver.toScheme B S hS).map (hq.fst' q)) :=
  h.property (𝟙 (yoneda.obj U)) (kernelPairYonedaIso B S hS hq).hom (hq.fst' q)
    (IsPullback.of_horiz_isIso ⟨by simp [kernelPairYonedaIso]⟩)

/-- If the second projection of `yoneda.obj U ×_F yoneda.obj U` is representable with `P`, then the
second projection of the object which represents it has `P`. -/
theorem property_kernelPair_snd (P : MorphismProperty Scheme.{u}) {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q)
    (h : (MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS)))
      (pullback.snd q q)) :
    P ((BigFppfOver.toScheme B S hS).map (hq.snd q)) :=
  h.property (𝟙 (yoneda.obj U)) (kernelPairYonedaIso B S hS hq).hom (hq.snd q)
    (IsPullback.of_horiz_isIso ⟨by simp [kernelPairYonedaIso]⟩)

/-- Let `U` be a quasi-separated scheme and `q : yoneda.obj U ⟶ F` a representable morphism. If one
of the projections `U ×_F U ⟶ U` is quasi-compact, then so is `U ×_F U ⟶ U ⨯ U`. -/
theorem quasiCompact_toScheme_map_kernelPairToProd {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q)
    (hU : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hqc : (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.fst q q) ∨
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.snd q q)) :
    QuasiCompact ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hq)) := by
  set T := BigFppfOver.toScheme B S hS
  obtain ⟨_, _⟩ := quasiSeparated_toScheme_map_prod B S hS U U hU hU
  rcases hqc with h | h
  · have h₁ : QuasiCompact (T.map (kernelPairToProd B S hS hq ≫ prod.fst)) := by
      simpa only [kernelPairToProd, prod.lift_fst] using property_kernelPair_fst B S hS _ hq h
    rw [T.map_comp] at h₁
    exact QuasiCompact.of_comp _ (T.map (prod.fst : U ⨯ U ⟶ U))
  · have h₁ : QuasiCompact (T.map (kernelPairToProd B S hS hq ≫ prod.snd)) := by
      simpa only [kernelPairToProd, prod.lift_snd] using property_kernelPair_snd B S hS _ hq h
    rw [T.map_comp] at h₁
    exact QuasiCompact.of_comp _ (T.map (prod.snd : U ⨯ U ⟶ U))

/-- Let `X` be an algebraic space over `S` with a surjective étale chart `q : yoneda.obj U ⟶ X`
such that `U` is quasi-separated and one of the projections `U ×_X U ⟶ U` is quasi-compact. Then
`X` is quasi-separated over `S`. -/
theorem isQuasiSeparatedOver_of_etaleAtlas_quasiCompact_projection
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (hAtlas : ∃ (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ X),
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q ∧
      ((MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.fst q q) ∨
       (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.snd q q))) :
    IsQuasiSeparatedOver B S hS X := by
  obtain ⟨U, q, hU, hsurj, hetale, hqc⟩ := hAtlas
  exact presheaf_diag_of_kernelPair B S hS (@QuasiCompact) hX.diagonal_representable
    (hetale.rep.isPullback' q) hsurj hetale
    (quasiCompact_toScheme_map_kernelPairToProd B S hS hetale.rep hU hqc)

end AlgebraicGeometry.Space
