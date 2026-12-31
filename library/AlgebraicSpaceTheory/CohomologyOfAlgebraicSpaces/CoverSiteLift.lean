/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverSiteLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverMorphism

/-!
# Morphisms to the covering scheme in Chow's lemma

## Main results

* `AlgebraicGeometry.Space.exists_hom_chowCoverObj_of_comp_chowProj_eq`: a morphism to `Z` whose
  composite with some `gᵢ` factors through the chart `W` is a morphism to `X'`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes over `S` whose image lies in an open subset `U` comes from a morphism of
the site to the open subscheme `U`. -/
theorem exists_hom_openSubObj_of_range_subset (T A : BigFppfOver B S hS)
    (U : T.left.obj.Opens)
    (z : (BigFppfOver.toScheme B S hS).obj A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hz : z ≫ B.inclusion.map T.hom = B.inclusion.map A.hom)
    (hrange : Set.range ⇑z ⊆ (U : Set T.left.obj)) :
    ∃ w : A ⟶ BigFppfOver.openSubObj B S hS T U,
      (BigFppfOver.toScheme B S hS).map w ≫ U.ι = z := by
  obtain ⟨a, ha⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS z hz
  refine ⟨openSubObjLift B S hS T U a (by rw [ha]; exact hrange), ?_⟩
  rw [openSubObjLift_toScheme_comp, ha]

variable (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))

/-- Let `z` be a morphism over `S` from a scheme of the site to `Z`. If `z ≫ gᵢ` factors through `W
⟶ Y`, then `z` factors through `X'`. -/
theorem exists_hom_chowCoverObj_of_comp_chowProj_eq (A : BigFppfOver B S hS)
    (z : (BigFppfOver.toScheme B S hS).obj A ⟶
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e).left.obj)
    (hz : z ≫ B.inclusion.map (chowImageObj B S hS X Wch c hc hsep Yo j n V e).hom =
      B.inclusion.map A.hom)
    (i : Fin (n + 1))
    (b : (BigFppfOver.toScheme B S hS).obj A ⟶ (BigFppfOver.toScheme B S hS).obj Wch)
    (hb : z ≫ chowProj B S hS X Wch c hc hsep Yo j n V e i =
      b ≫ (BigFppfOver.toScheme B S hS).map j) :
    ∃ w : A ⟶ chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj,
      (BigFppfOver.toScheme B S hS).map w ≫
          (unionPreimageOpens B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
            (chowProj B S hS X Wch c hc hsep Yo j n V e)
            (chartOpensRange B S hS j hj)).ι = z := by
  have hpre : Set.range ⇑z ⊆
      ((chowProj B S hS X Wch c hc hsep Yo j n V e i ⁻¹ᵁ chartOpensRange B S hS j hj :
        (chowImageObj B S hS X Wch c hc hsep Yo j n V e).left.obj.Opens) :
          Set (chowImageObj B S hS X Wch c hc hsep Yo j n V e).left.obj) :=
    range_subset_preimage_chartOpensRange B S hS j hj _ z b hb
  refine exists_hom_openSubObj_of_range_subset B S hS
    (chowImageObj B S hS X Wch c hc hsep Yo j n V e) A
    (unionPreimageOpens B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj)) z hz ?_
  refine hpre.trans ?_
  intro y hy
  exact (mem_unionPreimageOpens B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
    (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) y).2 ⟨i, hy⟩

end AlgebraicGeometry.Space

end
