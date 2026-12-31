/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductUniversallyClosed
public import Preliminaries.SitesAndSheaves.FiniteLimits

/-!
# Separated and proper morphisms from coproducts of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_isColimit_cofan`: a morphism from a coproduct is
  separated if its restrictions to the summands are.
* `AlgebraicGeometry.Space.isProper_of_isColimit_cofan`: a morphism from a finite coproduct is
  proper if its restrictions to the summands are.

## References

* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Pieces

variable {I : Type u} {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The morphism `F i ×_Y P ⟶ P ×_Y P` given by the summand `F i ⟶ P`. -/
def cofanSelfProdInj (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    pullback ((ι i).hom ≫ f) f ⟶ pullback f f :=
  pullback.lift (pullback.fst ((ι i).hom ≫ f) f ≫ (ι i).hom)
    (pullback.snd ((ι i).hom ≫ f) f) (by rw [Category.assoc]; exact pullback.condition)

/-- The graph `F i ⟶ F i ×_Y P` of the summand `F i ⟶ P`. -/
def cofanGraph (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    (F i).obj ⟶ pullback ((ι i).hom ≫ f) f :=
  pullback.lift (𝟙 _) (ι i).hom (Category.id_comp _)

/-- The morphism `F i ×_Y F i ⟶ F i ×_Y P` given by the summand `F i ⟶ P`. -/
def cofanDiagonalPiece (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    pullback ((ι i).hom ≫ f) ((ι i).hom ≫ f) ⟶ pullback ((ι i).hom ≫ f) f :=
  pullback.lift (pullback.fst ((ι i).hom ≫ f) ((ι i).hom ≫ f))
    (pullback.snd ((ι i).hom ≫ f) ((ι i).hom ≫ f) ≫ (ι i).hom)
    (by rw [Category.assoc]; exact pullback.condition)

/-- The morphism `F i ×_Y P ⟶ P ×_Y P` is the base change of `F i ⟶ P` along the first projection.
-/
theorem isPullback_cofanSelfProdInj (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    IsPullback (pullback.fst ((ι i).hom ≫ f) f) (cofanSelfProdInj B S hS ι f i)
      (ι i).hom (pullback.fst f f) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback f f)
  · simpa [cofanSelfProdInj, pullback.lift_snd] using IsPullback.of_hasPullback ((ι i).hom ≫ f) f
  · exact (pullback.lift_fst _ _ _).symm

/-- The graph of `F i ⟶ P` is the base change of the diagonal of `f` along `F i ×_Y P ⟶ P ×_Y P`. -/
theorem isPullback_cofanGraph (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    IsPullback (ι i).hom (cofanGraph B S hS ι f i) (pullback.diagonal f)
      (cofanSelfProdInj B S hS ι f i) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_cofanSelfProdInj B S hS ι f i).flip
  · have h : cofanGraph B S hS ι f i ≫ pullback.fst ((ι i).hom ≫ f) f = 𝟙 _ :=
      pullback.lift_fst _ _ _
    rw [h, pullback.diagonal_fst]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  · refine pullback.hom_ext ?_ ?_ <;>
      simp [cofanGraph, cofanSelfProdInj]

/-- The morphism `F i ×_Y F i ⟶ F i ×_Y P` is the base change of `F i ⟶ P` along the second
projection. -/
theorem isPullback_cofanDiagonalPiece (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    IsPullback (cofanDiagonalPiece B S hS ι f i)
      (pullback.snd ((ι i).hom ≫ f) ((ι i).hom ≫ f))
      (pullback.snd ((ι i).hom ≫ f) f) (ι i).hom := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback ((ι i).hom ≫ f) f)
  · simpa [cofanDiagonalPiece, pullback.lift_fst] using
      IsPullback.of_hasPullback ((ι i).hom ≫ f) ((ι i).hom ≫ f)
  · exact pullback.lift_snd _ _ _

/-- The graph of `F i ⟶ P` is the diagonal of `F i` over `Y` followed by `F i ×_Y F i ⟶ F i ×_Y P`.
-/
theorem cofanGraph_eq (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I) :
    cofanGraph B S hS ι f i
      = pullback.diagonal ((ι i).hom ≫ f) ≫ cofanDiagonalPiece B S hS ι f i := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp [cofanGraph, cofanDiagonalPiece]

/-- If `F i ⟶ Y` is separated and `F i ⟶ P` is a closed immersion, then the graph of `F i ⟶ P` is a
closed immersion. -/
theorem isClosedImmersion_cofanGraph (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I)
    (hsep : IsSeparated B S hS ((ι i).hom ≫ f))
    (hι : IsClosedImmersion B S hS (ι i).hom) :
    IsClosedImmersion B S hS (cofanGraph B S hS ι f i) := by
  have hpiece : IsClosedImmersion B S hS (cofanDiagonalPiece B S hS ι f i) :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback
      (isPullback_cofanDiagonalPiece B S hS ι f i).flip hι
  rw [cofanGraph_eq B S hS ι f i]
  exact isClosedImmersion_comp B S hS _ _ hsep hpiece

/-- The graph of `F i ⟶ P`, as a morphism to the image of `F i ×_Y P` in `P ×_Y P`, is the base
change of the diagonal of `f`. -/
theorem isPullback_cofanGraph_toRange (ι : ∀ i, F i ⟶ P) (f : P.obj ⟶ Y) (i : I)
    [Mono (cofanSelfProdInj B S hS ι f i)] :
    IsPullback (ι i).hom
      (cofanGraph B S hS ι f i ≫ Subfunctor.toRange (cofanSelfProdInj B S hS ι f i))
      (pullback.diagonal f) (Subfunctor.range (cofanSelfProdInj B S hS ι f i)).ι := by
  simpa using (isPullback_cofanGraph B S hS ι f i).paste_vert
    (IsPullback.of_vert_isIso (f := 𝟙 (pullback f f))
      (g := (Subfunctor.range (cofanSelfProdInj B S hS ι f i)).ι)
      ⟨by rw [Category.comp_id, Subfunctor.toRange_ι]⟩)

/-! ### Separated morphisms -/

/-- A morphism from a coproduct of algebraic spaces to an algebraic space is separated if its
restrictions to the summands are. -/
theorem isSeparated_of_isColimit_cofan {I : Type u}
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    (hPalg : IsAlgebraicSpace B S hS P.obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, IsSeparated B S hS ((ι i).hom ≫ f)) :
    IsSeparated B S hS f := by
  have hDalg : IsAlgebraicSpace B S hS (pullback f f) :=
    isAlgebraicSpace_pullback B S hS f f hPalg hPalg hY
  have hAalg : ∀ i, IsAlgebraicSpace B S hS (pullback ((ι i).hom ≫ f) f) := fun i ↦
    isAlgebraicSpace_pullback B S hS ((ι i).hom ≫ f) f (hF i) hPalg hY
  -- the self-product and its pieces, read in the category of sheaves
  let A : Sheaf (BigFppfOver.topology B S hS) (Type u) := ⟨pullback f f, hDalg.isSheaf⟩
  let As : I → Sheaf (BigFppfOver.topology B S hS) (Type u) := fun i ↦
    ⟨pullback ((ι i).hom ≫ f) f, (hAalg i).isSheaf⟩
  let t : A ⟶ P := ⟨pullback.fst f f⟩
  let pr : ∀ i, As i ⟶ A := fun i ↦ ⟨cofanSelfProdInj B S hS ι f i⟩
  let qr : ∀ i, As i ⟶ F i := fun i ↦ ⟨pullback.fst ((ι i).hom ≫ f) f⟩
  have hsq : ∀ i, IsPullback (pr i) (qr i) t (ι i) := fun i ↦
    CategoryTheory.Sheaf.isPullback_of_isPullback_hom
      (isPullback_cofanSelfProdInj B S hS ι f i).flip
  have hcolim : IsColimit (Cofan.mk A pr) :=
    (Sheaf.nonempty_isColimit_cofanMk_of_isPullback _ ι hP t pr qr hsq).some
  have hcover : IsZariskiCover B S hS I
      fun i ↦ Subfunctor.range (cofanSelfProdInj B S hS ι f i) :=
    isZariskiCover_range_cofan_inj pr hcolim hAalg
  refine presheaf_of_zariskiCover_presheaf_pullback_snd B S hS
    (inferInstance :
      IsZariskiLocalAtTarget (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}))
    hPalg hDalg hcover fun i ↦ ?_
  have hmono : Mono (cofanSelfProdInj B S hS ι f i) :=
    Sheaf.mono_hom_cofan_inj pr hcolim i
  rw [← (isPullback_cofanGraph_toRange B S hS ι f i).isoPullback_inv_snd]
  exact MorphismProperty.RespectsIso.precomp _ _ _
    (MorphismProperty.RespectsIso.postcomp _ _ _
      (isClosedImmersion_cofanGraph B S hS ι f i (hf i)
        (coproductIncl_isClosedImmersion B S hS F P ι hP i)))

/-! ### Proper morphisms -/

/-- A morphism from a finite coproduct of algebraic spaces to an algebraic space is proper if its
restrictions to the summands are. -/
theorem isProper_of_isColimit_cofan {I : Type u} [Finite I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, IsProper B S hS ((ι i).hom ≫ f)) :
    IsProper B S hS f :=
  isProper_of_isColimit_cofan_of_isSeparated B S hS ι hP hF hY f
    (isSeparated_of_isColimit_cofan B S hS ι hP hF
      (isAlgebraicSpace_finiteCoproduct B S hS (fun i ↦ (F i).obj) hF P ι hP) hY f
      fun i ↦ (hf i).1) hf

end Pieces

end AlgebraicGeometry.Space

end
