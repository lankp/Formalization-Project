/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeFunctorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartProjBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartsCartesian

/-!
# Base change of the relative `Proj`

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, and let `Φ : g^* 𝒜 ⟶ 𝒜'` be a
homomorphism for a morphism `g : S' ⟶ S` which is an isomorphism in each degree `n ≥ 0`. Then
`Proj_{S'}(𝒜')` is the pullback of `Proj_S(𝒜)` along `g` [Stacks, Tag 01O3].

## Main definitions

* `Cover.locallyDirectedOfOpensRange`: an open cover indexed by a preorder is locally directed if
  the images increase with the index and every point in the images of `i` and `j` lies in the image
  of some `k ≤ i, j`.
* `BaseChangeIndex`: the pairs of an affine open `W'` of `S'` and an affine open `W` of `S` with `W'
  ⊆ g⁻¹W`, ordered componentwise.
* `baseChangeBaseCover`: the cover of `S'` by the affine opens contained in the preimage of an
  affine open of `S`.
* `baseChangeCover`: the cover of `Proj_{S'}(𝒜')` by the `Proj 𝒜'(W')` for the affine opens `W'`
  contained in the preimage of an affine open of `S`.
* `chartBaseChangeHom`: the morphism `Proj 𝒜'(W') ⟶ Proj 𝒜(W) ⟶ Proj_S(𝒜)` for affine opens `W' ⊆
  g⁻¹W`.
* `relativeProjBaseChange`: the morphism `Proj_{S'}(𝒜') ⟶ Proj_S(𝒜)` induced by `Φ`.

## Main results

* `projInclusionMap_comp_chartBaseChangeHom`: the morphisms `Proj 𝒜'(W') ⟶ Proj_S(𝒜)` are compatible
  with shrinking `W'` and `W`.
* `isPullback_relativeProjBaseChange`: `Proj_{S'}(𝒜')` is the pullback of `Proj_S(𝒜)` along `g`.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal

universe u

namespace DCAG.RelativeProj

/-! ### Locally directed covers -/

/-- An open cover indexed by a preorder is locally directed if the images increase with the index
and every point in the images of `i` and `j` lies in the image of some `k ≤ i, j`. -/
@[instance_reducible]
def Cover.locallyDirectedOfOpensRange {X : Scheme.{u}} (𝒰 : X.OpenCover) [Preorder 𝒰.I₀]
    (hle : ∀ {i j : 𝒰.I₀}, i ≤ j → Set.range (𝒰.f i).base ⊆ Set.range (𝒰.f j).base)
    (hdir : ∀ (i j : 𝒰.I₀) (x : X), x ∈ (𝒰.f i).opensRange → x ∈ (𝒰.f j).opensRange →
      ∃ (k : 𝒰.I₀) (_ : k ≤ i) (_ : k ≤ j), x ∈ (𝒰.f k).opensRange) :
    𝒰.LocallyDirected where
  trans {i j} hij := IsOpenImmersion.lift (𝒰.f j) (𝒰.f i) (hle (leOfHom hij))
  trans_id i := by
    rw [← cancel_mono (𝒰.f i), Category.id_comp]
    exact IsOpenImmersion.lift_fac _ _ _
  trans_comp hij hjk := by
    rw [← cancel_mono (𝒰.f _), Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
  w hij := IsOpenImmersion.lift_fac _ _ _
  directed {i j} x := by
    have hx : (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) x ∈ (𝒰.f i).opensRange :=
      ⟨pullback.fst (𝒰.f i) (𝒰.f j) x, (Scheme.Hom.comp_apply _ _ x).symm⟩
    have hx' : (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) x ∈ (𝒰.f j).opensRange := by
      rw [pullback.condition]
      exact ⟨pullback.snd (𝒰.f i) (𝒰.f j) x, (Scheme.Hom.comp_apply _ _ x).symm⟩
    obtain ⟨k, hki, hkj, y, hy⟩ := hdir i j _ hx hx'
    refine ⟨k, homOfLE hki, homOfLE hkj, y, ?_⟩
    apply (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    exact ((Scheme.Hom.comp_apply _ _ y).symm.trans
      (congrArg (fun z ↦ z y) (IsOpenImmersion.lift_fac (𝒰.f i) (𝒰.f k) _))).trans hy

/-- The transition map of a locally directed open cover is the only morphism over the scheme. -/
theorem Cover.trans_eq_of_comp_f {X : Scheme.{u}} (𝒰 : X.OpenCover) [Preorder 𝒰.I₀]
    [𝒰.LocallyDirected] {i j : 𝒰.I₀} (hij : i ⟶ j) {t : 𝒰.X i ⟶ 𝒰.X j}
    (ht : t ≫ 𝒰.f j = 𝒰.f i) : 𝒰.trans hij = t := by
  rw [← cancel_mono (𝒰.f j), ht]
  exact 𝒰.trans_map hij

/-- A square remains cartesian if one of its morphisms is replaced by an equal one. -/
theorem isPullback_of_fst_eq {C : Type*} [Category C] {P X Y Z : C} {fst fst' : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {h : Y ⟶ Z} (e : fst = fst') (hsq : IsPullback fst snd f h) :
    IsPullback fst' snd f h := e ▸ hsq

/-- Let `A` be the preimage in `X'` of an open `V` of `S'`. If `A` is the pullback of `X ⟶ S` along
`V ⟶ S' ⟶ S`, so is `X' ×_{S'} V`. -/
theorem isPullback_snd_fst_comp {X' X S' S A V : Scheme.{u}} (c : X' ⟶ X) (p' : X' ⟶ S')
    (pp : X ⟶ S) (gg : S' ⟶ S) (ι : V ⟶ S') (α : A ⟶ X') (a : A ⟶ V)
    (hchart : IsPullback α a p' ι)
    (htot : IsPullback (α ≫ c) a pp (ι ≫ gg)) :
    IsPullback (pullback.snd p' ι) (pullback.fst p' ι ≫ c) (ι ≫ gg) pp := by
  refine htot.flip.of_iso' hchart.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_comp_eq,
      hchart.isoPullback_hom_snd]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_comp_eq, ← Category.assoc,
      hchart.isoPullback_hom_fst]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]

namespace Situation

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)

/-! ### Pairs of affine opens -/

/-- The pairs of an affine open `W'` of `S'` and an affine open `W` of `S` with `W' ⊆ g⁻¹W`, ordered
componentwise. -/
abbrev BaseChangeIndex (g : s'.base ⟶ s.base) : Type u :=
  {p : s'.base.affineOpens × s.base.affineOpens // p.1.1 ≤ g ⁻¹ᵁ p.2.1}

/-- A point `y` of an open `U` of `S'` with image in an open `V` of `S` lies in an affine open `W' ⊆
U` with `W' ⊆ g⁻¹W` for some affine open `W ⊆ V`. -/
private theorem exists_baseChangeIndex_le (y : s'.base) (U : s'.base.Opens)
    (V : s.base.Opens) (hy : y ∈ U) (hgy : g.base y ∈ V) :
    ∃ p : BaseChangeIndex g, y ∈ p.1.1.1 ∧ p.1.1.1 ≤ U ∧ p.1.2.1 ≤ V := by
  obtain ⟨W, hW, hgyW, hWle⟩ := Opens.isBasis_iff_nbhd.mp s.base.isBasis_affineOpens hgy
  obtain ⟨W', hW', hyW', hle'⟩ := Opens.isBasis_iff_nbhd.mp s'.base.isBasis_affineOpens
    (show y ∈ U ⊓ g ⁻¹ᵁ W from ⟨hy, hgyW⟩)
  exact ⟨⟨(⟨W', hW'⟩, ⟨W, hW⟩), hle'.trans inf_le_right⟩, hyW', hle'.trans inf_le_left, hWle⟩

/-- A point of an open `U` of `S'` lies in an affine open `W' ⊆ U` with `W' ⊆ g⁻¹W` for some affine
open `W` of `S`. -/
theorem exists_baseChangeIndex (y : s'.base) (U : s'.base.Opens) (hy : y ∈ U) :
    ∃ p : BaseChangeIndex g, y ∈ p.1.1.1 ∧ p.1.1.1 ≤ U :=
  let ⟨p, h₁, h₂, _⟩ := exists_baseChangeIndex_le g y U ⊤ hy trivial
  ⟨p, h₁, h₂⟩

/-! ### The covers -/

/-- The cover of `S'` by the affine opens contained in the preimage of an affine open of `S`. -/
def baseChangeBaseCover : s'.base.OpenCover :=
  Scheme.Cover.mkOfCovers (BaseChangeIndex g) (fun p ↦ p.1.1.1.toScheme)
    (fun p ↦ p.1.1.1.ι) (fun y ↦ by
      obtain ⟨p, hy, -⟩ := exists_baseChangeIndex g y ⊤ trivial
      exact ⟨p, ⟨y, hy⟩, rfl⟩)

/-- The morphisms of the cover `baseChangeBaseCover` are the inclusions of the affine opens `W'`. -/
@[simp] theorem baseChangeBaseCover_f (p : BaseChangeIndex g) :
    (baseChangeBaseCover g).f p = p.1.1.1.ι := rfl

/-- For an affine open `W` of the base, `Proj 𝒜(W) ⟶ Proj_S(𝒜)` is an open immersion. -/
instance isOpenImmersion_relativeProjChart (t : Situation.{u}) (W : t.base.affineOpens) :
    IsOpenImmersion (relativeProjChart t W) :=
  (chartData t).isOpenImmersion_chartι W

/-- The image of `Proj 𝒜(W)` in the relative `Proj` is the inverse image of `W`. -/
theorem opensRange_relativeProjChart (t : Situation.{u}) (W : t.base.affineOpens) :
    (relativeProjChart t W).opensRange = relativeProjToBase t ⁻¹ᵁ W.1 :=
  ((chartData t).toBase_preimage_coe W).symm

/-- A point of the relative `Proj` lies in the image of `Proj 𝒜(W)` if and only if it lies over `W`.
-/
theorem mem_opensRange_relativeProjChart (t : Situation.{u}) (W : t.base.affineOpens)
    (x : relativeProj t) :
    x ∈ (relativeProjChart t W).opensRange ↔ relativeProjToBase t x ∈ W.1 := by
  rw [opensRange_relativeProjChart]
  exact Iff.rfl

/-- The cover of `Proj_{S'}(𝒜')` by the `Proj 𝒜'(W')` for the affine opens `W'` contained in the
preimage of an affine open of `S`. -/
def baseChangeCover : (relativeProj s').OpenCover :=
  Scheme.Cover.mkOfCovers (BaseChangeIndex g)
    (fun p ↦ Proj (s'.sectionRingGrading p.1.1.1)) (fun p ↦ relativeProjChart s' p.1.1)
    (fun x ↦ by
      obtain ⟨p, hy, -⟩ := exists_baseChangeIndex g (relativeProjToBase s' x) ⊤ trivial
      obtain ⟨y, hyx⟩ := (mem_opensRange_relativeProjChart s' p.1.1 x).mpr hy
      exact ⟨p, y, hyx⟩)

/-- The morphisms of the cover `baseChangeCover` are the `Proj 𝒜'(W') ⟶ Proj_{S'}(𝒜')`. -/
@[simp] theorem baseChangeCover_f (p : BaseChangeIndex g) :
    (baseChangeCover g).f p = relativeProjChart s' p.1.1 := rfl

/-- The index set of the cover is ordered componentwise. -/
instance preorderBaseChangeCoverI₀ : Preorder (baseChangeCover g).I₀ :=
  inferInstanceAs (Preorder (BaseChangeIndex g))

/-- The images of the cover increase with the index. -/
theorem baseChangeCover_hle {p q : (baseChangeCover g).I₀} (hpq : p ≤ q) :
    Set.range ((baseChangeCover g).f p).base ⊆ Set.range ((baseChangeCover g).f q).base := by
  change (relativeProjChart s' p.1.1).opensRange ≤ (relativeProjChart s' q.1.1).opensRange
  rw [opensRange_relativeProjChart, opensRange_relativeProjChart]
  exact fun z hz ↦ hpq.1 hz

/-- A point in the images of `p` and `q` lies in the image of some `r ≤ p, q`. -/
theorem baseChangeCover_hdir (p q : (baseChangeCover g).I₀) (x : relativeProj s')
    (hp : x ∈ ((baseChangeCover g).f p).opensRange)
    (hq : x ∈ ((baseChangeCover g).f q).opensRange) :
    ∃ (r : (baseChangeCover g).I₀) (_ : r ≤ p) (_ : r ≤ q),
      x ∈ ((baseChangeCover g).f r).opensRange := by
  have hp' := (mem_opensRange_relativeProjChart s' p.1.1 x).mp hp
  have hq' := (mem_opensRange_relativeProjChart s' q.1.1 x).mp hq
  obtain ⟨r, hyr, hrU, hrV⟩ := exists_baseChangeIndex_le g (relativeProjToBase s' x)
    (p.1.1.1 ⊓ q.1.1.1) (p.1.2.1 ⊓ q.1.2.1) ⟨hp', hq'⟩ ⟨p.2 hp', q.2 hq'⟩
  exact ⟨r, ⟨hrU.trans inf_le_left, hrV.trans inf_le_left⟩,
    ⟨hrU.trans inf_le_right, hrV.trans inf_le_right⟩,
    (mem_opensRange_relativeProjChart s' r.1.1 x).mpr hyr⟩

/-- The cover of `Proj_{S'}(𝒜')` is locally directed. -/
instance locallyDirectedBaseChangeCover : (baseChangeCover g).LocallyDirected :=
  Cover.locallyDirectedOfOpensRange _ (baseChangeCover_hle g) (baseChangeCover_hdir g)

/-- The transition maps of the cover are the morphisms `Proj 𝒜'(W₁') ⟶ Proj 𝒜'(W₂')`. -/
theorem baseChangeCover_trans {p q : (baseChangeCover g).I₀} (hpq : p ⟶ q) :
    (baseChangeCover g).trans hpq =
      projInclusionMap s' p.1.1.1 q.1.1.1 (leOfHom hpq).1 p.1.1.2 q.1.1.2 :=
  Cover.trans_eq_of_comp_f _ hpq (relativeProjChart_transition s' (leOfHom hpq).1)

/-! ### The morphism of the relative `Proj` -/

variable (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)
  (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ)))

/-- The morphism `Proj 𝒜'(W') ⟶ Proj 𝒜(W) ⟶ Proj_S(𝒜)` for affine opens `W' ⊆ g⁻¹W`. -/
def chartBaseChangeHom (W : s.base.affineOpens) (W' : s'.base.affineOpens)
    (h : W'.1 ≤ g ⁻¹ᵁ W.1) : Proj (s'.sectionRingGrading W'.1) ⟶ relativeProj s :=
  AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.1 W'.1 h)
    (irrelevant_le_gradedBaseChange g Φ W W' h hΦ) ≫ relativeProjChart s W

/-- The morphisms `Proj 𝒜'(W') ⟶ Proj_S(𝒜)` are compatible with shrinking `W'` and `W`. -/
theorem projInclusionMap_comp_chartBaseChangeHom {W₁ W₂ : s.base.affineOpens}
    {W₁' W₂' : s'.base.affineOpens} (hW : W₁ ≤ W₂) (hW' : W₁'.1 ≤ W₂'.1)
    (h₁ : W₁'.1 ≤ g ⁻¹ᵁ W₁.1) (h₂ : W₂'.1 ≤ g ⁻¹ᵁ W₂.1) :
    projInclusionMap s' W₁'.1 W₂'.1 hW' W₁'.2 W₂'.2 ≫ chartBaseChangeHom g Φ hΦ W₂ W₂' h₂ =
      chartBaseChangeHom g Φ hΦ W₁ W₁' h₁ := by
  have hirrW : (s.chartGrading W₁)₊ ≤ ((s.chartGrading W₂)₊).map (s.gradedRestrict hW) :=
    s.chartsCartesian.irrelevant_le hW
  have hirrW' : (s'.chartGrading W₁')₊ ≤ ((s'.chartGrading W₂')₊).map (s'.gradedRestrict hW') :=
    s'.chartsCartesian.irrelevant_le hW'
  have hle : W₁'.1 ≤ g ⁻¹ᵁ W₂.1 := h₁.trans fun z hz ↦ hW hz
  rw [chartBaseChangeHom, chartBaseChangeHom,
    show projInclusionMap s' W₁'.1 W₂'.1 hW' W₁'.2 W₂'.2 =
      AlgebraicGeometry.Proj.map (s'.gradedRestrict hW') hirrW' from rfl,
    ← Category.assoc, ← AlgebraicGeometry.Proj.map_comp,
    AlgebraicGeometry.Proj.map_congr
      (gradedRestrict_comp_gradedBaseChange g Φ W₂.1 hW' h₂ hle) _
      (irrelevant_le_gradedBaseChange g Φ W₂ W₁' hle hΦ),
    ← relativeProjChart_transition s hW,
    show projInclusionMap s W₁.1 W₂.1 hW W₁.2 W₂.2 =
      AlgebraicGeometry.Proj.map (s.gradedRestrict hW) hirrW from rfl,
    ← Category.assoc, ← AlgebraicGeometry.Proj.map_comp,
    AlgebraicGeometry.Proj.map_congr
      (gradedBaseChange_comp_gradedRestrict g Φ hW W₁'.1 h₁ hle) _
      (irrelevant_le_gradedBaseChange g Φ W₂ W₁' hle hΦ)]

/-- The morphisms `Proj 𝒜'(W') ⟶ Proj_S(𝒜)`, as a family on the cover. -/
def baseChangeChartHom (p : (baseChangeCover g).I₀) :
    (baseChangeCover g).X p ⟶ relativeProj s :=
  chartBaseChangeHom g Φ hΦ p.1.2 p.1.1 p.2

/-- The morphisms `Proj 𝒜'(W') ⟶ Proj_S(𝒜)` are compatible with the transition maps of the cover. -/
theorem baseChangeChartHom_trans {p q : (baseChangeCover g).I₀} (hpq : p ⟶ q) :
    (baseChangeCover g).trans hpq ≫ baseChangeChartHom g Φ hΦ q =
      baseChangeChartHom g Φ hΦ p :=
  (congrArg (fun z ↦ z ≫ baseChangeChartHom g Φ hΦ q) (baseChangeCover_trans g hpq)).trans
    (projInclusionMap_comp_chartBaseChangeHom g Φ hΦ (leOfHom hpq).2 (leOfHom hpq).1 p.2 q.2)

/-- The morphism `Proj_{S'}(𝒜') ⟶ Proj_S(𝒜)` induced by `Φ`. -/
def relativeProjBaseChange : relativeProj s' ⟶ relativeProj s :=
  (baseChangeCover g).glueMorphismsOfLocallyDirected (baseChangeChartHom g Φ hΦ)
    (fun hij ↦ baseChangeChartHom_trans g Φ hΦ hij)

/-- The restriction of `relativeProjBaseChange` to `Proj 𝒜'(W')` is the morphism through `Proj
𝒜(W)`. -/
theorem relativeProjChart_comp_relativeProjBaseChange (p : (baseChangeCover g).I₀) :
    relativeProjChart s' p.1.1 ≫ relativeProjBaseChange g Φ hΦ = baseChangeChartHom g Φ hΦ p :=
  (baseChangeCover g).map_glueMorphismsOfLocallyDirected (baseChangeChartHom g Φ hΦ)
    (fun hij ↦ baseChangeChartHom_trans g Φ hΦ hij) p

/-! ### The base-change square -/

/-- `Proj 𝒜'(W')` is the pullback of `Proj_S(𝒜)` along `W' ⟶ S' ⟶ S`. -/
theorem isPullback_chartBaseChangeHom (W : s.base.affineOpens)
    (W' : s'.base.affineOpens) (h : W'.1 ≤ g ⁻¹ᵁ W.1) :
    IsPullback (chartBaseChangeHom g Φ hΦ W W' h) (projInclusionToOpen s' W'.1 W'.2)
      (relativeProjToBase s) (W'.1.ι ≫ g) := by
  have key := (isPullback_projInclusionToOpen_gradedBaseChange g Φ W W' h hΦ).paste_horiz
    (relativeProjChart_isPullback s W)
  rwa [Scheme.Hom.resLE_comp_ι] at key

/-- `Proj_{S'}(𝒜')` is the pullback of `Proj_S(𝒜)` along `g`. -/
theorem isPullback_relativeProjBaseChange :
    IsPullback (relativeProjBaseChange g Φ hΦ) (relativeProjToBase s')
      (relativeProjToBase s) g :=
  (Scheme.isPullback_of_openCover (relativeProjToBase s') (relativeProjBaseChange g Φ hΦ) g
    (relativeProjToBase s) (baseChangeBaseCover g) (fun p ↦
      DCAG.RelativeProj.isPullback_snd_fst_comp (relativeProjBaseChange g Φ hΦ)
        (relativeProjToBase s') (relativeProjToBase s) g p.1.1.1.ι
        (relativeProjChart s' p.1.1) (projInclusionToOpen s' p.1.1.1 p.1.1.2)
        (relativeProjChart_isPullback s' p.1.1)
        (isPullback_of_fst_eq
          (relativeProjChart_comp_relativeProjBaseChange g Φ hΦ p).symm
          (isPullback_chartBaseChangeHom g Φ hΦ p.1.2 p.1.1 p.2)))).flip

end Situation

end DCAG.RelativeProj

end
