/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverMinimalDegreeImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartSplitLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverValuativeExistence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalDegreeFibreBound

/-!
# The image of the covering scheme in Chow's lemma

## Main results

* `AlgebraicGeometry.Space.subset_range_pointsMap_chowCoverHom`: the image of `X' ⟶ X` contains the
  locus over which the chart has degree `n + 1`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace SpacesEtale

variable (X : AlgebraicSpaces B S hS)

/-- Let `U` be the locus over which the chart `W ⟶ X` is finite locally free of rank `m + 1`. The
points of `U` are in the image of `V ⟶ W ⟶ X`, for each projection `V ⟶ W`. -/
theorem mem_range_pointsMap_diagonalComplementProj_comp_of_mem
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (m : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).obj)
    (U : Set (points B S hS X.obj))
    (hU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X.obj),
      IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} (m + 1))
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ U))
    (i : Fin (m + 1)) (x : points B S hS X.obj) (hx : x ∈ U) :
    x ∈ Set.range (pointsMap B S hS (yoneda.obj V)
      (yoneda.map (diagonalComplementProj B S hS X W c hc hsep (m + 1) V e i) ≫ c)) := by
  obtain ⟨K, _, hK, b, ξ, Vf, q, iW, hsq, hrank, hξ⟩ :=
    exists_fibre_isFiniteLocallyFreeOfRank B S hS W c hc (m + 1) U hU hx
  have h := mem_range_pointsMap_diagonalComplementProj_comp B S hS X W c hc hsep m V e hK b ξ Vf q
    iW hsq hrank i
  rwa [hξ] at h

end SpacesEtale

/-! ### The image of the covering scheme -/

/-- The image of `X' ⟶ X` contains the locus over which the chart is finite locally free of rank `n
+ 1`. -/
theorem subset_range_pointsMap_chowCoverHom (X : AlgebraicSpaces B S hS)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ)
    (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))
    (U : Set (points B S hS X.obj))
    (hU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X.obj),
      IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj Wch) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} (n + 1))
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ U))
    (ρ : ∀ i : Fin (n + 1), preimageObj B S hS
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e)
      (chartOpensRange B S hS j hj) i ⟶ Wch)
    (hρ : ∀ i, chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ i =
      SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i)
    (ψ : yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj) ⟶ X.obj)
    (hψ : ∀ i, yoneda.map (chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i) ≫ ψ =
      yoneda.map (ρ i) ≫ c)
    (i : Fin (n + 1)) :
    U ⊆ Set.range (pointsMap B S hS
      (yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)) ψ) := by
  intro x hx
  obtain ⟨y, hy⟩ := SpacesEtale.mem_range_pointsMap_diagonalComplementProj_comp_of_mem
    B S hS X Wch c hc hsep n V e U hU i x hx
  refine ⟨pointsMap B S hS (yoneda.obj V)
    (yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i)) y, ?_⟩
  rw [← hy, ← Function.comp_apply (f := pointsMap B S hS
      (yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)) ψ),
    ← pointsMap_comp B S hS (yoneda.obj V)
      (yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i)) ψ,
    yoneda_map_chowDenseIncl_comp B S hS X Wch c hc hsep Yo j n V e hj ρ hρ ψ hψ i]

end AlgebraicGeometry.Space

end
