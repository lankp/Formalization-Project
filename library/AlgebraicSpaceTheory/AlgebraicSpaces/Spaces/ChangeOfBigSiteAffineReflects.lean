/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteAffineReflects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEnlargement
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid

/-!
# The inverse image on a larger big fppf site reflects affine morphisms

## Main results

* `AlgebraicGeometry.isAffineHom_of_isAffineHom_changeBigSite`

## References

* [Stacks Project, Tag 03WE](https://stacks.math.columbia.edu/tag/03WE)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- An algebraic space over `S` is an affine scheme if its inverse image on a larger big fppf site
is. -/
private theorem exists_isAffine_of_iso_changeBigSite (P : AlgebraicSpaces B S hS)
    (W : BigAffineFppf B' S (largerContains h hS))
    (e : ((changeBigSite B B' h S hS).obj P).obj ≅
      yoneda.obj ((BigAffineFppf.inclusion B' S (largerContains h hS)).obj W)) :
    ∃ T : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧
      Nonempty (yoneda.obj T ≅ P.obj) := by
  let hS' : B'.Contains S := largerContains h hS
  have : P.obj.IsRepresentable := isRepresentable_of_isRepresentable_changeBigSite B B' h S hS P
    (Functor.IsRepresentable.mk' e.symm)
  let T : BigFppfOver B S hS := P.obj.reprX
  let eP : (schemeSpaceFunctor B S hS).obj T ≅ P := ObjectProperty.isoMk _ P.obj.reprW
  let eTW : (inclusionOver h S hS).obj T ≅ (BigAffineFppf.inclusion B' S hS').obj W :=
    Yoneda.fullyFaithful.preimageIso (changeBigSiteObjYonedaIso B B' h S hS T ≪≫
      (ObjectProperty.ι (fun G ↦ IsAlgebraicSpace B' S hS' G)).mapIso
        ((changeBigSite B B' h S hS).mapIso eP) ≪≫ e)
  have : IsAffine ((BigFppfOver.toScheme B' S hS').obj
    ((BigAffineFppf.inclusion B' S hS').obj W)) := W.property
  exact ⟨T, IsAffine.of_isIso ((BigFppfOver.toScheme B' S hS').mapIso eTW).hom, ⟨P.obj.reprW⟩⟩

/-- A morphism of algebraic spaces over `S` is affine if its inverse image on a larger big fppf site
is. -/
theorem isAffineHom_of_isAffineHom_changeBigSite {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : Space.IsAffineHom B' S (largerContains h hS)
      ((changeBigSite B B' h S hS).map f).hom) :
    Space.IsAffineHom B S hS f.hom := by
  intro Z g
  let hS' : B'.Contains S := largerContains h hS
  let F := changeBigSite B B' h S hS
  let i := inclusionOver h S hS
  let Zo : BigFppfOver B S hS := (BigAffineFppf.inclusion B S hS).obj Z
  let gA : (schemeSpaceFunctor B S hS).obj Zo ⟶ Y := ObjectProperty.homMk g
  let P := AlgebraicSpaces.fiberProduct B S hS f gA
  let eZ := changeBigSiteObjYonedaIso B B' h S hS Zo
  obtain ⟨W', p', q', hW'⟩ := hf ⟨i.obj Zo, Z.property⟩ (eZ.hom ≫ (F.map gA).hom)
  have sq := (isPullback_hom_map_fibreProduct_changeBigSite B B' h S hS f gA).of_iso (Iso.refl _)
    (Iso.refl _) eZ.symm (Iso.refl _) rfl (Category.id_comp _).symm rfl
    (Iso.inv_hom_id_assoc eZ _).symm
  let e : (F.obj P).obj ≅ yoneda.obj ((BigAffineFppf.inclusion B' S hS').obj W') :=
    sq.isoIsPullback _ _ hW'
  obtain ⟨T, hT, ⟨eT⟩⟩ := exists_isAffine_of_iso_changeBigSite B B' h S hS P W' e
  refine ⟨⟨T, hT⟩, eT.hom ≫ pullback.fst f.hom g,
    Yoneda.fullyFaithful.preimage (eT.hom ≫ pullback.snd f.hom g), ?_⟩
  refine (IsPullback.of_hasPullback f.hom g).of_iso eT.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Iso.inv_hom_id_assoc eT _).symm ?_ (by simp) (by simp)
  rw [Yoneda.fullyFaithful.map_preimage]
  exact (Iso.inv_hom_id_assoc eT _).symm

end AlgebraicGeometry
