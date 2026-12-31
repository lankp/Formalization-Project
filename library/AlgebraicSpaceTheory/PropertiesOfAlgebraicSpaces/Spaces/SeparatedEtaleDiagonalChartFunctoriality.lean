/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedEtaleDiagonalChartFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartDecomposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
import SchemeTheory.EtaleMorphismsOfSchemes.OpenImmersionPostcompose
import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation

/-!
# The decomposition of a chart by the diagonal is functorial

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces over `S`, with relative diagonal
`Δ : X ⟶ X ×_Y X`.  An étale chart `V` of `X ×_Y X` is the disjoint union of the chart
`V ×_{X ×_Y X} X`, which is open and closed in `V`, and its complement.  This decomposition is
functorial in `V`.

## Main definitions

* `AlgebraicGeometry.Space.diagonalChartMap`: the morphism of the charts `V ×_{X ×_Y X} X`.
* `AlgebraicGeometry.Space.diagonalChartComplementMap`: the morphism of the complements.

## Main results

* `AlgebraicGeometry.Space.range_toScheme_map_snd_of_factor`: the image of the projection is
  compatible with base change along a morphism of charts.
* `AlgebraicGeometry.Space.diagonalChartMap_comp_diagonalChartHom`,
  `AlgebraicGeometry.Space.diagonalChartComplementMap_comp_diagonalChartComplementHom`: both
  morphisms commute with the inclusions into the charts.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Inclusions of opens and the inclusion into the ambient chart -/

/-- The morphism of open subcharts of an inclusion of opens is a morphism over the chart. -/
theorem openChartHomOfLE_comp_openChartInclusion (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (U : SmallEtale B S hS F) {O O' : (chartScheme U).Opens} (h : O ≤ O') :
    openChartHomOfLE B S hS F U h ≫ openChartInclusion B S hS F U O' =
      openChartInclusion B S hS F U O :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (openSubHomOfLE_comp_openSubHom ((SmallEtale.toOver B S hS F).obj U) h))

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Functoriality of the base-changed piece -/

/-- The morphism `W ×_{X ×_Y X} X ⟶ V ×_{X ×_Y X} X` of a morphism of charts `W ⟶ V`. -/
noncomputable abbrev diagonalChartMap (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChart B S hS f het hsep W ⟶ diagonalChart B S hS f het hsep V :=
  (smallEtalePostcomp B S hS (selfFibreDiagonal B S hS f)
      (isEtale_selfFibreDiagonal B S hS f het)).map
    ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).map k)

/-- `diagonalChartMap` commutes with the inclusions into the charts. -/
theorem diagonalChartMap_comp_diagonalChartHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChartMap B S hS f het hsep k ≫ diagonalChartHom B S hS f het hsep V =
      diagonalChartHom B S hS f het hsep W ≫ k :=
  (smallEtalePostcompBaseChangeAdjunction B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).counit.naturality k

/-! ### The image comparison -/

/-- Let the étale chart `g` of `X ×_Y X` be the composite of `v` with a chart `V`.  The image of the
projection to the base change of `Δ` along `g` is the preimage along `v` of the image at `V`. -/
theorem range_toScheme_map_snd_of_factor (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    {V' : BigFppfOver B S hS} (v : V' ⟶ V.1.left)
    (g : yoneda.obj V' ⟶ (selfFibreSquare B S hS f).1)
    (hg : yoneda.map v ≫ V.1.hom = g) :
    Set.range ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_selfFibreDiagonal B S hS f hsep).snd g)) =
      (BigFppfOver.toScheme B S hS).map v ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (diagonalChartProj B S hS f hsep V)) := by
  subst hg
  have hoi := isOpenImmersion_diagonalChartProj B S hS f het hsep V
  set T := BigFppfOver.toScheme B S hS
  set hrep := relativelyRepresentable_selfFibreDiagonal B S hS f hsep
  have he := chartBaseChangeCompIso_hom_snd B S hS (selfFibreDiagonal B S hS f) hrep V v
  have h1 : Set.range (T.map (hrep.snd (yoneda.map v ≫ V.obj.hom))) =
      Set.range (T.map (pullback.fst v (hrep.snd V.obj.hom))) := by
    rw [← he, T.map_comp]
    exact (AlgebraicGeometry.SmallEtale.scheme_range_comp_iso _ _).symm
  have h2 : Set.range (T.map (pullback.fst v (hrep.snd V.obj.hom))) =
      Set.range (pullback.fst (T.map v) (T.map (hrep.snd V.obj.hom))) := by
    rw [← PreservesPullback.iso_hom_fst T v (hrep.snd V.obj.hom)]
    exact AlgebraicGeometry.SmallEtale.scheme_range_comp_iso _ _
  exact h1.trans (h2.trans (AlgebraicGeometry.IsOpenImmersion.range_pullbackFst _ _))

/-- The image of the diagonal at `W` is the preimage along `k` of the image at `V`. -/
private theorem diagonalChartRange_eq_comap (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChartRange B S hS f hsep W = chartSchemeMap k ⁻¹' diagonalChartRange B S hS f hsep V :=
  range_toScheme_map_snd_of_factor B S hS f het hsep V
    ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map k) W.obj.hom
    (yoneda_map_toOver_map_comp_hom k)

/-! ### Functoriality of the complementary piece -/

/-- The complement of the image of the diagonal at `W` is contained in the preimage of the
complement at `V`. -/
theorem diagonalChartComplementOpens_le_comap (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChartComplementOpens B S hS f het hsep W ≤
      chartSchemeMap k ⁻¹ᵁ diagonalChartComplementOpens B S hS f het hsep V :=
  fun _ hx hmem ↦ hx ((diagonalChartRange_eq_comap B S hS f het hsep k).ge hmem)

/-- The morphism of the complements of the diagonal of a morphism of charts `W ⟶ V`. -/
noncomputable def diagonalChartComplementMap (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChartComplement B S hS f het hsep W ⟶
      diagonalChartComplement B S hS f het hsep V :=
  openChartHomOfLE B S hS (selfFibreSquare B S hS f).1 W
      (diagonalChartComplementOpens_le_comap B S hS f het hsep k) ≫
    openChartRestrict B S hS (selfFibreSquare B S hS f).1 k
      (diagonalChartComplementOpens B S hS f het hsep V)

/-- `diagonalChartComplementMap` commutes with the inclusions into the charts. -/
theorem diagonalChartComplementMap_comp_diagonalChartComplementHom (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    {W V : SmallEtale B S hS (selfFibreSquare B S hS f).1} (k : W ⟶ V) :
    diagonalChartComplementMap B S hS f het hsep k ≫
        diagonalChartComplementHom B S hS f het hsep V =
      diagonalChartComplementHom B S hS f het hsep W ≫ k :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun m ↦ openChartHomOfLE B S hS (selfFibreSquare B S hS f).1 W
        (diagonalChartComplementOpens_le_comap B S hS f het hsep k) ≫ m)
      (openChartRestrict_comp_openChartInclusion B S hS (selfFibreSquare B S hS f).1 k
        (diagonalChartComplementOpens B S hS f het hsep V))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun m ↦ m ≫ k)
          (openChartHomOfLE_comp_openChartInclusion B S hS (selfFibreSquare B S hS f).1 W
            (diagonalChartComplementOpens_le_comap B S hS f het hsep k)))))

end AlgebraicGeometry.Space
