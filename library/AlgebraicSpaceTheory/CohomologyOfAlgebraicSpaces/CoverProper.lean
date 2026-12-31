/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverDenseOpen
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverValuativeExistence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ProperRefinedValuative

/-!
# The covering scheme in Chow's lemma is proper over the algebraic space

## Main results

* `AlgebraicGeometry.Space.isProper_chowCoverHom`: the morphism `X' ⟶ X` is proper.

## References

* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)

/-- The morphism from `V` to its scheme-theoretic image `Z` is dominant if `V` is quasi-compact over
the fibre product. -/
theorem isDominant_denseToImage
    (hVqc : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) :
    _root_.AlgebraicGeometry.IsDominant ((BigFppfOver.toScheme B S hS).map
      (denseToImage B S hS X Wch c hc hsep Yo j n V e)) := by
  have := hVqc
  have hqc : AlgebraicGeometry.QuasiCompact (Scheme.Hom.toImage
      ((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) := by
    have h1 : AlgebraicGeometry.QuasiCompact
        (((BigFppfOver.toScheme B S hS).map
            (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).toImage ≫
          ((BigFppfOver.toScheme B S hS).map
            (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι) := by
      rw [Scheme.Hom.toImage_imageι]
      exact hVqc
    have := h1
    exact QuasiCompact.of_comp
      (((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).toImage)
      (((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι)
  have := hqc
  have hstd : IsSchemeTheoreticallyDominant (Scheme.Hom.toImage
      ((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) :=
    Scheme.Hom.isSchemeTheoreticallyDominant_toImage _
  have := hstd
  exact inferInstanceAs (_root_.AlgebraicGeometry.IsDominant (Scheme.Hom.toImage
    ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))))

variable (hj : _root_.AlgebraicGeometry.IsOpenImmersion
  ((BigFppfOver.toScheme B S hS).map j))

/-- The inclusion of `X'` in `Z` is an open immersion. -/
theorem isOpenImmersion_chowCoverObjι :
    _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map
      (chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj)) := by
  have h : _root_.AlgebraicGeometry.IsOpenImmersion
      (unionPreimageOpens B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj)).ι :=
    inferInstance
  rw [chowCoverObjι_toScheme]
  exact h

/-- If `V` is quasi-compact over the fibre product, then its points are dense in `X'`. -/
theorem denseRange_pointsMap_chowDenseIncl
    (hVqc : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) (i₀ : Fin (n + 1)) :
    letI : TopologicalSpace (points B S hS
        (yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj))) :=
      pointTopology B S hS _
    DenseRange (pointsMap B S hS (yoneda.obj V)
      (yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀))) := by
  refine denseRange_pointsMap_yoneda_map_of_comp_isOpenImmersion B S hS
    (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀)
    (chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj)
    (isOpenImmersion_chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj) ?_
  rw [chowDenseIncl_comp_chowCoverObjι]
  exact isDominant_denseToImage B S hS X Wch c hc hsep Yo j n V e hVqc

/-- Let `X` be separated over `S`, the chart `W ⟶ X` surjective and `Y` proper over `S`. Let `V` be
quasi-compact, also over the fibre product, and `X'` quasi-separated and H-quasi-projective over
`S`. If `n + 1` distinct lifts of a field-valued point of `X` to `W` are always all its lifts, then
`X' ⟶ X` is proper. -/
theorem isProper_chowCoverHom
    (hcs : IsSurjective B S hS c)
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom))
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (hVqc : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)))
    (hVc : CompactSpace ((BigFppfOver.toScheme B S hS).obj V))
    (hX'qs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj
      (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)))
    (hqp : IsHQuasiProjective
      (B.inclusion.map (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj).hom))
    (hmatch : ∀ (K' : Type u) (_ : Field K') (T' : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (CommRingCat.of K'))
      (ξ : yoneda.obj T' ⟶ X.obj) (w : Fin (n + 1) → (T' ⟶ Wch)),
      (∀ k, yoneda.map (w k) ≫ c = ξ) → Function.Injective w →
        ∀ v : T' ⟶ Wch, yoneda.map v ≫ c = ξ → ∃ k, v = w k)
    (ρ : ∀ i : Fin (n + 1), preimageObj B S hS
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e)
      (chartOpensRange B S hS j hj) i ⟶ Wch)
    (hρ : ∀ i, chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ i =
      SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i)
    (ψ : yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj) ⟶ X.obj)
    (hψ : ∀ i, yoneda.map (chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i) ≫ ψ =
      yoneda.map (ρ i) ≫ c)
    (i₀ : Fin (n + 1)) :
    IsProper B S hS ψ :=
  isProper_of_refinedValuativeCriterion B S hS
    (isAlgebraicSpace_yoneda B S hS V)
    (isAlgebraicSpace_yoneda B S hS (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj))
    X.2 (yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀)) ψ
    (isQuasiCompact_of_isHQuasiProjective_source B S hS _ ψ hXsep hqp)
    (isQuasiCompact_yoneda_map_of_compactSpace B S hS
      (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀) hVc hX'qs)
    (isQuasiSeparated_of_isHQuasiProjective_source B S hS _ ψ hqp)
    (isLocallyOfFiniteType_of_isHQuasiProjective_source B S hS _ ψ X.2 hqp)
    (denseRange_pointsMap_chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj hVqc i₀)
    (fun q _ _ ↦ subsingleton_lift_of_isHQuasiProjective_source B S hS _ ψ hqp q)
    (fun q g hg ↦ exists_dominatingExtension_lift_chowCover B S hS X Wch c hc hsep hcs Yo j n V
      e hj hYo hXsep hmatch ρ hρ ψ hψ i₀ q g hg)

end AlgebraicGeometry.Space

end
