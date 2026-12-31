/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison

/-!
# Comparison maps of right adjoints under base change, for abstract adjunctions

Let `Rf_* ⊣ a` and `Rf'_* ⊣ a'` be adjunctions with tensor products, pullbacks and projection
formulas, and let `G`, `G'` be functors from the categories of the first to those of the second, as
the derived pullbacks along the horizontal arrows of a cartesian square. If the base change maps are
compatible with the projection formulas and the traces, then `G'` maps the comparison map `Lf^* K ⊗
a(L) ⟶ a(K ⊗ L)` to that for `G K` and `G L`.

## Main results

* `CategoryTheory.Adjunction.comparison_baseChange`: the comparison maps are compatible with `G`,
  `G'`.

## References

* [Stacks Project, Tag 0E5R](https://stacks.math.columbia.edu/tag/0E5R)
* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Adjunction

variable {CX CY CX' CY' : Type*} [Category CX] [Category CY] [Category CX'] [Category CY']
  {R : CX ⥤ CY} {R' : CX' ⥤ CY'} {P : CY ⥤ CX} {P' : CY' ⥤ CX'}
  {TX : CX ⥤ CX ⥤ CX} {TY : CY ⥤ CY ⥤ CY} {TX' : CX' ⥤ CX' ⥤ CX'} {TY' : CY' ⥤ CY' ⥤ CY'}
  {a : CY ⥤ CX} (adja : R ⊣ a) {a' : CY' ⥤ CX'} (adja' : R' ⊣ a')
  (p : ∀ E K, (TY.obj K).obj (R.obj E) ⟶ R.obj ((TX.obj (P.obj K)).obj E)) [∀ E K, IsIso (p E K)]
  (p' : ∀ E K, (TY'.obj K).obj (R'.obj E) ⟶ R'.obj ((TX'.obj (P'.obj K)).obj E))
  [∀ E K, IsIso (p' E K)]
  (hp' : ∀ {E E'} (φ : E ⟶ E') K, (TY'.obj K).map (R'.map φ) ≫ p' E' K =
    p' E K ≫ R'.map ((TX'.obj (P'.obj K)).map φ))
  (cmp : ∀ K L, (TX.obj (P.obj K)).obj (a.obj L) ⟶ a.obj ((TY.obj K).obj L))
  (hcmp : ∀ K L, R.map (cmp K L) ≫ adja.counit.app ((TY.obj K).obj L) =
    inv (p (a.obj L) K) ≫ (TY.obj K).map (adja.counit.app L))
  (cmp' : ∀ K L, (TX'.obj (P'.obj K)).obj (a'.obj L) ⟶ a'.obj ((TY'.obj K).obj L))
  (hcmp' : ∀ K L, R'.map (cmp' K L) ≫ adja'.counit.app ((TY'.obj K).obj L) =
    inv (p' (a'.obj L) K) ≫ (TY'.obj K).map (adja'.counit.app L))
  (G : CY ⥤ CY') (G' : CX ⥤ CX')
  (β : ∀ E, G.obj (R.obj E) ⟶ R'.obj (G'.obj E)) [∀ E, IsIso (β E)]
  (hβ : ∀ {E E'} (φ : E ⟶ E'), G.map (R.map φ) ≫ β E' = β E ≫ R'.map (G'.map φ))
  (α : ∀ L, G'.obj (a.obj L) ⟶ a'.obj (G.obj L))
  (hα : ∀ L, β (a.obj L) ≫ R'.map (α L) ≫ adja'.counit.app (G.obj L) =
    G.map (adja.counit.app L))
  (c : ∀ K, G'.obj (P.obj K) ⟶ P'.obj (G.obj K))
  (μY : ∀ K L, G.obj ((TY.obj K).obj L) ⟶ (TY'.obj (G.obj K)).obj (G.obj L))
  (hμY : ∀ K {L L'} (φ : L ⟶ L'), μY K L ≫ (TY'.obj (G.obj K)).map (G.map φ) =
    G.map ((TY.obj K).map φ) ≫ μY K L')
  (μX : ∀ M N, G'.obj ((TX.obj M).obj N) ⟶ (TX'.obj (G'.obj M)).obj (G'.obj N))
  (hhex : ∀ E K, μY K (R.obj E) ≫ (TY'.obj (G.obj K)).map (β E) ≫ p' (G'.obj E) (G.obj K) =
    G.map (p E K) ≫ β ((TX.obj (P.obj K)).obj E) ≫
      R'.map (μX _ E ≫ (TX'.map (c K)).app (G'.obj E)))

include hp' hcmp hcmp' hβ hα hμY hhex in
/-- The comparison map for `(K, L)`, mapped by `G'` and followed by `α : G' ∘ a ⟶ a' ∘ G`, is the
comparison map for `(G K, G L)` after the comparisons of `G` and `G'` with the tensor products and
the pullbacks. -/
theorem comparison_baseChange (K L : CY) :
    G'.map (cmp K L) ≫ α _ ≫ a'.map (μY K L) =
      μX (P.obj K) (a.obj L) ≫ (TX'.map (c K)).app _ ≫
        (TX'.obj (P'.obj (G.obj K))).map (α L) ≫ cmp' (G.obj K) (G.obj L) := by
  apply (adja'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [← cancel_epi (G.map (p (a.obj L) K) ≫ β ((TX.obj (P.obj K)).obj (a.obj L)))]
  have e1 := adja'.counit.naturality (μY K L)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at e1
  have e4 : p (a.obj L) K ≫ R.map (cmp K L) ≫ adja.counit.app ((TY.obj K).obj L) =
      (TY.obj K).map (adja.counit.app L) := by
    rw [hcmp, IsIso.hom_inv_id_assoc]
  rw [Category.assoc, e1, ← reassoc_of% (hβ (cmp K L)), reassoc_of% (hα ((TY.obj K).obj L)),
    ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, e4]
  refine (hμY K (adja.counit.app L)).symm.trans ?_
  have f2' : p' (G'.obj (a.obj L)) (G.obj K) ≫ R'.map ((TX'.obj (P'.obj (G.obj K))).map (α L)) ≫
      inv (p' (a'.obj (G.obj L)) (G.obj K)) = (TY'.obj (G.obj K)).map (R'.map (α L)) := by
    rw [← reassoc_of% (hp' (α L) (G.obj K)), IsIso.hom_inv_id, Category.comp_id]
  have f3 := hhex (a.obj L) K
  rw [Functor.map_comp] at f3
  rw [hcmp', Category.assoc, ← reassoc_of% f3, reassoc_of% f2',
    ← (TY'.obj (G.obj K)).map_comp, ← (TY'.obj (G.obj K)).map_comp, hα L]
  rfl

end CategoryTheory.Adjunction

end
