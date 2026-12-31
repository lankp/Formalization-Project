/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/DiagonalComplementImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementObj
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdOverBase

/-!
# The complement of the diagonals inside a fibre product over the base

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isImmersion_diagonalComplementToOverProdObj`: if `X` is
  separated over `S`, then immersions of the chart `W` in schemes `Yᵢ` give an immersion of the
  complement of the diagonals in the fibre product of the `Yᵢ` over `S`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- Let `X` be separated over `S`, `W ⟶ X` a separated étale chart, and `V` a scheme that represents
the complement of the diagonals in the `(n + 1)`-fold fibre product of `W` over `X`. Immersions `W ⟶
Y i` over `S` give an immersion of `V` in the fibre product of the `Y i` over `S`. -/
theorem isImmersion_diagonalComplementToOverProdObj (W : BigFppfOver B S hS)
    (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hT : IsTerminal T)
    (hXsep : IsSeparated B S hS (hT.from X.obj)) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (n + 1) hsep)).obj)
    (Y : Fin (n + 1) → BigFppfOver B S hS) (j : ∀ i, W ⟶ Y i)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (j i))) :
    _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map
      (diagonalComplementToOverProdObj B S hS X W c hc hsep (n + 1) V e Y j)) := by
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_isImmersion_selfProdOverBase B S hS X hT hXsep
    (chartObj B S hS X W c hc) n (fun i ↦ yoneda.obj (Y i)) (fun i ↦ yoneda.map (j i)) fun i ↦
      (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) (j i)).2 (hj i)
  let Ψ : yoneda.obj V ⟶ yoneda.obj (overProdObj B S hS Y) :=
    (e.hom ≫ ((toSpaces B S hS X).map
      (diagonalComplementι B S hS X (chartObj B S hS X W c hc) (n + 1) hsep)).hom) ≫
      Φ ≫ (yonedaOverProdObjIso B S hS Y).hom
  have hΨ : IsImmersion B S hS Ψ :=
    isImmersion_comp B S hS _ _ (isImmersion_of_isOpenImmersion B S hS
      (isOpenImmersion_diagonalComplementObjι B S hS X W c hc hsep (n + 1) V e))
      (isImmersion_comp B S hS _ _ hΦ
        (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _)))
  have hpre : diagonalComplementToOverProdObj B S hS X W c hc hsep (n + 1) V e Y j =
      yoneda.preimage Ψ := by
    refine overProdObj_hom_ext B S hS Y fun i ↦ yoneda.map_injective ?_
    rw [diagonalComplementToOverProdObj_comp_π, Functor.map_comp, Functor.map_comp,
      Functor.map_preimage, yoneda_map_diagonalComplementProj,
      hom_toSpaces_map_diagonalComplementπ B S hS X (chartObj B S hS X W c hc) (n + 1) hsep i]
    simp only [Ψ, Category.assoc, yonedaOverProdObjIso_hom_comp_π, hΦc i]
    exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (Category.assoc _ _ _))
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) _).1 ?_
  rw [hpre, Functor.map_preimage]
  exact hΨ

end AlgebraicGeometry.Space.SpacesEtale

end
