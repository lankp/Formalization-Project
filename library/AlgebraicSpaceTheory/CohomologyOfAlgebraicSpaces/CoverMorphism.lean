/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementImmersion
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageSite
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant

/-!
# The covering scheme in Chow's lemma and its morphism to the algebraic space

Let `c : W ⟶ X` be a separated étale chart, `j : W ⟶ Y` an open immersion over `S`, and `V` the
complement of the diagonals in the `(n + 1)`-fold fibre product of `W` over `X`.

## Main definitions

* `AlgebraicGeometry.Space.chowImageObj`: the scheme-theoretic image `Z` of `V` in the `(n +
  1)`-fold fibre product of `Y` over `S`.
* `AlgebraicGeometry.Space.chowProj`: the projections `gᵢ : Z ⟶ Y`.
* `AlgebraicGeometry.Space.chowCoverObj`: the open subscheme `X' = ⋃ᵢ gᵢ⁻¹(W)` of `Z`.

## Main results

* `AlgebraicGeometry.Space.exists_chowCoverHom`: if `X` is separated over `S` and `V` is
  quasi-compact over the fibre product, then the projections `gᵢ⁻¹(W) ⟶ W ⟶ X` glue to a morphism
  `X' ⟶ X`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism from `V` to the `(n + 1)`-fold fibre product of `Y` over `S`. -/
def chowToOverProd (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj) :
    V ⟶ overProdObj B S hS (fun _ : Fin (n + 1) ↦ Yo) :=
  SpacesEtale.diagonalComplementToOverProdObj B S hS X Wch c hc hsep (n + 1) V e
    (fun _ ↦ Yo) fun _ ↦ j

variable (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)

/-- The scheme-theoretic image `Z` of `V` in the `(n + 1)`-fold fibre product of `Y` over `S`. -/
def chowImageObj : BigFppfOver B S hS :=
  schemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)

/-- The projection `gᵢ : Z ⟶ Y`. -/
def chowProj (i : Fin (n + 1)) :
    (chowImageObj B S hS X Wch c hc hsep Yo j n V e).left.obj ⟶
      (BigFppfOver.toScheme B S hS).obj Yo :=
  ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι ≫
    (BigFppfOver.toScheme B S hS).map (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i)

/-- The projection `gᵢ` is the inclusion of `Z` followed by the projection of the fibre product. -/
theorem chowProj_eq (i : Fin (n + 1)) :
    chowProj B S hS X Wch c hc hsep Yo j n V e i =
      ((BigFppfOver.toScheme B S hS).map
          (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι ≫
        (BigFppfOver.toScheme B S hS).map
          (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i) :=
  rfl

/-- The projection `gᵢ` is a morphism over `S`. -/
theorem chowProj_comp_hom (i : Fin (n + 1)) :
    chowProj B S hS X Wch c hc hsep Yo j n V e i ≫ B.inclusion.map Yo.hom =
      B.inclusion.map (chowImageObj B S hS X Wch c hc hsep Yo j n V e).hom := by
  have hw := toScheme_map_comp_hom B S hS (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i)
  have key : ((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι ≫
        (BigFppfOver.toScheme B S hS).map
          (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i) ≫ B.inclusion.map Yo.hom =
      B.inclusion.map (schemeImageObj B S hS
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).hom := by
    rw [hw]
    exact (schemeImageObj_hom B S hS _).symm
  exact (Category.assoc _ _ _).trans key

/-- The morphism `V ⟶ Z` followed by `gᵢ` is the projection `V ⟶ W` followed by `j`. -/
theorem toSchemeImageObj_comp_chowProj (i : Fin (n + 1)) :
    (BigFppfOver.toScheme B S hS).map
        (toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)) ≫
      chowProj B S hS X Wch c hc hsep Yo j n V e i =
    (BigFppfOver.toScheme B S hS).map
        (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i) ≫
      (BigFppfOver.toScheme B S hS).map j := by
  have h1 : (BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e) ≫
      (BigFppfOver.toScheme B S hS).map
        (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i) =
      (BigFppfOver.toScheme B S hS).map
        (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i) ≫
      (BigFppfOver.toScheme B S hS).map j := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (BigFppfOver.toScheme B S hS).map
      (SpacesEtale.diagonalComplementToOverProdObj_comp_π B S hS X Wch c hc hsep (n + 1) V e
        (fun _ ↦ Yo) (fun _ ↦ j) i)
  have h2 : ((BigFppfOver.toScheme B S hS).map
        (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).toImage ≫
      (((BigFppfOver.toScheme B S hS).map
          (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι ≫
        (BigFppfOver.toScheme B S hS).map
          (overProdObjπ B S hS (fun _ : Fin (n + 1) ↦ Yo) i)) =
      (BigFppfOver.toScheme B S hS).map
        (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i) ≫
      (BigFppfOver.toScheme B S hS).map j := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, h1]
  exact h2

/-! ### The covering of `X'` -/

/-- The image of an open immersion of the site, as an open subset of the target. -/
def chartOpensRange {A D : BigFppfOver B S hS} (k : A ⟶ D)
    (hk : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map k)) :
    ((BigFppfOver.toScheme B S hS).obj D).Opens :=
  have := hk
  ((BigFppfOver.toScheme B S hS).map k).opensRange

/-- If `a ≫ g` factors through the open immersion `k`, then the image of `a` lies in the preimage
under `g` of the image of `k`. -/
theorem range_subset_preimage_chartOpensRange {A D : BigFppfOver B S hS} (k : A ⟶ D)
    (hk : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map k))
    {T A' : Scheme.{u}} (gg : T ⟶ (BigFppfOver.toScheme B S hS).obj D) (a : A' ⟶ T)
    (b : A' ⟶ (BigFppfOver.toScheme B S hS).obj A)
    (h : a ≫ gg = b ≫ (BigFppfOver.toScheme B S hS).map k) :
    Set.range ⇑a ⊆ (gg ⁻¹ᵁ chartOpensRange B S hS k hk : Set T) := by
  have := hk
  rw [Set.range_subset_iff]
  intro y
  change gg.base (a.base y) ∈ chartOpensRange B S hS k hk
  refine ⟨b.base y, ?_⟩
  have hy := congrArg (fun f : A' ⟶ (BigFppfOver.toScheme B S hS).obj D ↦ f.base y) h
  simpa using hy.symm

/-- The preimage under `g` of the image of `k` is mapped by `g` into the image of `k`. -/
theorem range_ι_comp_subset_chartOpensRange {A D : BigFppfOver B S hS} (k : A ⟶ D)
    (hk : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map k))
    {T : Scheme.{u}} (gg : T ⟶ (BigFppfOver.toScheme B S hS).obj D) :
    Set.range ⇑((gg ⁻¹ᵁ chartOpensRange B S hS k hk).ι ≫ gg) ⊆
      Set.range ⇑((BigFppfOver.toScheme B S hS).map k) := by
  have := hk
  rw [Set.range_subset_iff]
  intro x
  have hx : gg.base (((gg ⁻¹ᵁ chartOpensRange B S hS k hk).ι).base x) ∈
      chartOpensRange B S hS k hk := x.2
  exact hx

variable (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))

/-- The covering scheme `X' = ⋃ᵢ gᵢ⁻¹(W)`. -/
def chowCoverObj : BigFppfOver B S hS :=
  unionPreimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
    (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj)

/-- The morphism from `V` to `gᵢ⁻¹(W)`. -/
def chowDenseLift (i : Fin (n + 1)) :
    V ⟶ preimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i :=
  openSubObjLift B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
    (chowProj B S hS X Wch c hc hsep Yo j n V e i ⁻¹ᵁ chartOpensRange B S hS j hj)
    (toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))
    (range_subset_preimage_chartOpensRange B S hS j hj _ _ _
      (toSchemeImageObj_comp_chowProj B S hS X Wch c hc hsep Yo j n V e i))

/-- The morphism from `V` to `gᵢ⁻¹(W)`, followed by the inclusion in `Z`, is `V ⟶ Z`. -/
theorem chowDenseLift_comp_preimageObjι (i : Fin (n + 1)) :
    chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫
        preimageObjι B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
          (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i =
      toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e) :=
  openSubObjLift_comp_openSubHom B S hS _ _ _ _

/-! ### The glued morphism -/

/-- The restriction of `gᵢ` to `gᵢ⁻¹(W)` is a morphism `gᵢ⁻¹(W) ⟶ W` over `S`. -/
theorem exists_hom_preimageObj_chowProj (i : Fin (n + 1)) :
    ∃ ρ : preimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e)
        (chartOpensRange B S hS j hj) i ⟶ Wch,
      (BigFppfOver.toScheme B S hS).map ρ ≫ (BigFppfOver.toScheme B S hS).map j =
        (chowProj B S hS X Wch c hc hsep Yo j n V e i ⁻¹ᵁ chartOpensRange B S hS j hj).ι ≫
          chowProj B S hS X Wch c hc hsep Yo j n V e i := by
  have hjo := hj
  let l := IsOpenImmersion.lift ((BigFppfOver.toScheme B S hS).map j) _
    (range_ι_comp_subset_chartOpensRange B S hS j hj (chowProj B S hS X Wch c hc hsep Yo j n V e i))
  have hl : l ≫ (BigFppfOver.toScheme B S hS).map j = _ := IsOpenImmersion.lift_fac _ _ _
  have hS' : l ≫ B.inclusion.map Wch.hom = B.inclusion.map (preimageObj B S hS
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i).hom := by
    rw [← toScheme_map_comp_hom B S hS j, ← Category.assoc, hl, Category.assoc,
      chowProj_comp_hom B S hS X Wch c hc hsep Yo j n V e i]
    exact toScheme_map_comp_hom B S hS (preimageObjι B S hS _
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i)
  obtain ⟨ρ, hρ⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS
    (X := preimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i) l hS'
  exact ⟨ρ, (congrArg (· ≫ (BigFppfOver.toScheme B S hS).map j) hρ).trans hl⟩

/-- A morphism `ρ : gᵢ⁻¹(W) ⟶ W` that is the restriction of `gᵢ` is the projection `V ⟶ W` on `V`.
-/
theorem chowDenseLift_comp_eq (i : Fin (n + 1))
    (ρ : preimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i ⟶ Wch)
    (hρ : (BigFppfOver.toScheme B S hS).map ρ ≫ (BigFppfOver.toScheme B S hS).map j =
      (chowProj B S hS X Wch c hc hsep Yo j n V e i ⁻¹ᵁ chartOpensRange B S hS j hj).ι ≫
        chowProj B S hS X Wch c hc hsep Yo j n V e i) :
    chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ =
      SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i := by
  have hjo := hj
  refine (BigFppfOver.toScheme B S hS).map_injective
    ((cancel_mono ((BigFppfOver.toScheme B S hS).map j)).1 ?_)
  rw [Functor.map_comp, Category.assoc, hρ]
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ chowProj B S hS X Wch c hc hsep Yo j n V e i)
      (openSubObjLift_toScheme_comp B S hS _ _ _ _)).trans
      (toSchemeImageObj_comp_chowProj B S hS X Wch c hc hsep Yo j n V e i))

/-- If `X` is separated over `S` and `V` is quasi-compact over the fibre product, then `V` is a
quasi-compact and scheme-theoretically dense open subscheme of its scheme-theoretic image. -/
theorem isOpenImmersion_quasiCompact_isDominant_toSchemeImageObj
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (hj : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map j))
    (hVqc : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) :
    let v := (BigFppfOver.toScheme B S hS).map
      (toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))
    _root_.AlgebraicGeometry.IsOpenImmersion v ∧ AlgebraicGeometry.QuasiCompact v ∧
      IsSchemeTheoreticallyDominant v := by
  refine ⟨isOpenImmersion_toSchemeImageObj B S hS _
    (SpacesEtale.isImmersion_diagonalComplementToOverProdObj B S hS X Wch c hc hsep
      (isTerminalYonedaTerminalObj B S hS) hXsep n V e (fun _ ↦ Yo) (fun _ ↦ j) fun _ ↦ hj)
    (Or.inl hVqc), ?_, ?_⟩
  · have h {X Y : Scheme.{u}} (f : X ⟶ Y) (_ : QuasiCompact f) : QuasiCompact f.toImage :=
      inferInstance
    rw [toSchemeImageObj_toScheme]
    exact h _ hVqc
  · rw [toSchemeImageObj_toScheme]
    exact Scheme.Hom.isSchemeTheoreticallyDominant_toImage _

/-- Let `X` be separated over `S` and `V` quasi-compact over the `(n + 1)`-fold fibre product of
`Y`. There are morphisms `ρ i : gᵢ⁻¹(W) ⟶ W` that restrict to the projections on `V`, and a unique
morphism `X' ⟶ X` that is `ρ i` followed by the chart on `gᵢ⁻¹(W)`. -/
theorem exists_chowCoverHom (q : X.obj ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS))))
    (hq : IsSeparated B S hS q)
    (hVqc : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e))) :
    ∃ ρ : ∀ i : Fin (n + 1), preimageObj B S hS
        (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e)
        (chartOpensRange B S hS j hj) i ⟶ Wch,
      (∀ i, chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ i =
          SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i) ∧
        ∃! ψ : (yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj) :
            (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X.obj,
          ∀ i, yoneda.map (unionPreimageIncl B S hS
              (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
              (chowProj B S hS X Wch c hc hsep Yo j n V e)
              (chartOpensRange B S hS j hj) i) ≫ ψ = yoneda.map (ρ i) ≫ c := by
  have hjo := hj
  obtain rfl := (isTerminalYonedaTerminalObj B S hS).hom_ext q
    ((isTerminalYonedaTerminalObj B S hS).from X.obj)
  obtain ⟨hvo, hvq, hvdom⟩ := isOpenImmersion_quasiCompact_isDominant_toSchemeImageObj B S hS X
    Wch c hc hsep Yo j n V e hq inferInstance hVqc
  choose ρ hρ using exists_hom_preimageObj_chowProj B S hS X Wch c hc hsep Yo j n V e hj
  have hcomp (i) := chowDenseLift_comp_eq B S hS X Wch c hc hsep Yo j n V e hj i (ρ i) (hρ i)
  refine ⟨ρ, hcomp, existsUnique_glueHom_unionPreimageObj_of_eq_on_dominant B S hS
    (chowImageObj B S hS X Wch c hc hsep Yo j n V e) (chowProj B S hS X Wch c hc hsep Yo j n V e)
    (chartOpensRange B S hS j hj) X.2 _ hq
    (toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)) hvo hvq hvdom
    (chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj)
    (chowDenseLift_comp_preimageObjι B S hS X Wch c hc hsep Yo j n V e hj)
    (fun i ↦ yoneda.map (ρ i) ≫ c) fun i i' ↦ ?_⟩
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hcomp i,
    hcomp i']
  exact SpacesEtale.yoneda_map_diagonalComplementProj_comp_chart_eq B S hS X Wch c hc hsep
    (n + 1) V e i i'

end AlgebraicGeometry.Space

end
