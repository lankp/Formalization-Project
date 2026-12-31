/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityChartRigidity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FamilyEffectivityChartTransport

/-!
# Morphisms from the scheme of a chart

Let `D` be a descent datum for an fpqc covering of schemes, with a chart on a scheme `W` over the
base. A morphism from `W` to a scheme over the base is determined by its composites with the
projections of the chart, and the schemes of two charts of `D` are isomorphic compatibly with the
projections.

## Main definitions

* `AlgebraicGeometry.DescentData.Chart.isoOfCharts`: the isomorphism between the schemes of two
  charts.

## Main results

* `AlgebraicGeometry.DescentData.Chart.hom_ext_of_proj_comp_eq_of_fpqc`: morphisms from the scheme
  of a chart are determined on the projections.
* `AlgebraicGeometry.DescentData.Chart.ofIso_proj`,
  `AlgebraicGeometry.DescentData.Chart.pulledBack_proj`: the projections of the image of a chart
  under an isomorphism and of the chart of a pullback.

## References

* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

namespace Chart

section Projections

attribute [local implicit_reducible] CanonicalDatum.datum CanonicalDatum.functor

/-- The projections of the chart given by an isomorphism with a canonical descent datum. -/
lemma ofIsoCanonicalDatum_proj {D : DescentData f} (W : Over S)
    (e : D ≅ (canonicalFamilyDescentFunctor f).functor.obj W) (i : ι) :
    (ofIsoCanonicalDatum W e).proj i = (e.hom.hom i).left ≫ pullback.fst W.hom (f i) := by
  change (e.hom.hom i).left ≫ (eqToHom ((canonicalFamilyDescentFunctor f).obj W i)).left ≫
      pullback.fst W.hom (f i) = _
  simp only [eqToHom_refl, Over.id_left, Category.id_comp]

/-- The projections of `ofIso e C` are the components of the inverse of `e` followed by those of
`C`. -/
lemma ofIso_proj {D E : DescentData f} (e : D ≅ E) (C : D.Chart) (i : ι) :
    (ofIso e C).proj i = (e.inv.hom i).left ≫ C.proj i := by
  refine (ofIsoCanonicalDatum_proj C.base (e.symm ≪≫ C.isoCanonicalDatum) i).trans
    ((congrArg (· ≫ pullback.fst _ _) ?_).trans ((Category.assoc _ _ _).trans
      (congrArg ((e.inv.hom i).left ≫ ·) (C.objIso_hom_left_fst i))))
  rw [Iso.trans_hom, DescentData.comp_hom, Over.comp_left, isoCanonicalDatum_hom_hom,
    Iso.symm_hom]

end Projections

/-! ### Extensionality -/

/-- If the canonical descent functor is faithful, a morphism from the scheme of a chart is
determined by its composites with the projections. -/
theorem hom_ext_of_proj_comp_eq (hfaith : (canonicalFamilyDescentFunctor f).functor.Faithful)
    {D : DescentData f} (C : D.Chart) {T : Over S} {a b : C.base ⟶ T}
    (h : ∀ i, C.proj i ≫ a.left = C.proj i ≫ b.left) : a = b := by
  have := hfaith
  refine (canonicalFamilyDescentFunctor f).functor.map_injective (DescentData.hom_ext fun i ↦ ?_)
  have hmap : ∀ e : C.base ⟶ T, ((canonicalFamilyDescentFunctor f).functor.map e).hom i =
      (Over.pullback (f i)).map e := fun _ ↦ rfl
  rw [hmap, hmap]
  have hiso : IsIso (C.objIso i).hom.left := (Over.forget (X i)).map_isIso (C.objIso i).hom
  refine Over.OverMorphism.ext (pullback.hom_ext ?_
    (by simp only [Over.pullback_map_left, pullback.lift_snd]))
  rw [← cancel_epi (C.objIso i).hom.left]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  rw [C.objIso_hom_left_fst_assoc, C.objIso_hom_left_fst_assoc]
  exact h i

/-- For an fpqc covering family, a morphism from the scheme of a chart is determined by its
composites with the projections. -/
theorem hom_ext_of_proj_comp_eq_of_fpqc {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) {D : DescentData 𝒰.f}
    (C : D.Chart) {T : Over S} {a b : C.base ⟶ T}
    (h : ∀ i, C.proj i ≫ a.left = C.proj i ≫ b.left) : a = b :=
  (canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc h𝒰).elim fun hff ↦
    hom_ext_of_proj_comp_eq hff.faithful C h

/-- Let `C` be a chart for an fpqc covering family of `S` and `g : S ⟶ W` a morphism.  Two morphisms
over `W` from the scheme of `C` agree if they agree after the projections. -/
theorem hom_ext_of_comp_eq_of_fpqc {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) {D : DescentData 𝒰.f}
    (C : D.Chart) {Y W : Scheme.{u}} (g : S ⟶ W) (q : Y ⟶ W) {a b : C.base.left ⟶ Y}
    (ha : a ≫ q = C.base.hom ≫ g) (hb : b ≫ q = C.base.hom ≫ g)
    (h : ∀ i, C.proj i ≫ a = C.proj i ≫ b) : a = b := by
  have key : (Over.homMk (pullback.lift a C.base.hom ha) (pullback.lift_snd _ _ _) :
      C.base ⟶ Over.mk (pullback.snd q g)) =
        Over.homMk (pullback.lift b C.base.hom hb) (pullback.lift_snd _ _ _) := by
    refine hom_ext_of_proj_comp_eq_of_fpqc h𝒰 C fun i ↦ ?_
    simp only [Over.homMk_left]
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using h i
    · simp only [Category.assoc, pullback.lift_snd]
  simpa only [Over.homMk_left, pullback.lift_fst] using
    congrArg (fun x ↦ Over.Hom.left x ≫ pullback.fst q g) key

/-! ### Comparison of two charts -/

variable {𝒰 : PreZeroHypercover.{u} S}

/-- The morphism between the schemes of two charts for an fpqc covering family which is
compatible with the projections. -/
def chartHom (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) {D : DescentData 𝒰.f}
    (C C' : D.Chart) : C.base ⟶ C'.base :=
  (existsUnique_hom_comp_proj_eq_of_fpqc h𝒰 C C').exists.choose

/-- The morphism `chartHom` is compatible with the projections. -/
@[reassoc]
lemma proj_comp_chartHom (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S)
    {D : DescentData 𝒰.f} (C C' : D.Chart) (i : 𝒰.I₀) :
    C.proj i ≫ (chartHom h𝒰 C C').left = C'.proj i :=
  (existsUnique_hom_comp_proj_eq_of_fpqc h𝒰 C C').exists.choose_spec i

/-- The schemes of two charts for an fpqc covering family are isomorphic, compatibly with the
projections. -/
def isoOfCharts (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S)
    {D : DescentData 𝒰.f} (C C' : D.Chart) : C.base ≅ C'.base where
  hom := chartHom h𝒰 C C'
  inv := chartHom h𝒰 C' C
  hom_inv_id := hom_ext_of_proj_comp_eq_of_fpqc h𝒰 C fun i ↦ by
    rw [Over.comp_left, Over.id_left, Category.comp_id, ← Category.assoc,
      proj_comp_chartHom, proj_comp_chartHom]
  inv_hom_id := hom_ext_of_proj_comp_eq_of_fpqc h𝒰 C' fun i ↦ by
    rw [Over.comp_left, Over.id_left, Category.comp_id, ← Category.assoc,
      proj_comp_chartHom, proj_comp_chartHom]

/-- The isomorphism `isoOfCharts` is compatible with the projections. -/
@[reassoc]
lemma proj_comp_isoOfCharts_hom (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S)
    {D : DescentData 𝒰.f} (C C' : D.Chart) (i : 𝒰.I₀) :
    C.proj i ≫ (isoOfCharts h𝒰 C C').hom.left = C'.proj i :=
  proj_comp_chartHom h𝒰 C C' i

/-! ### The chart of a pulled-back datum -/

section PulledBack

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pullbackFunctor
  MorphismOfSchemeFamilies.pulledBackDatum CanonicalDatum.datum CanonicalDatum.functor

/-- A projection of the chart of a pullback, followed by the projection to the scheme of the
given chart, is the projection to the component of the given descent datum followed by that of
the chart. -/
@[reassoc]
lemma pulledBack_proj (F : MorphismOfSchemeFamilies.{u}) {E : DescentData F.targetFamily.f}
    (C : E.Chart) (i : F.sourceFamily.I₀) :
    (pulledBack F C).proj i ≫ pullback.fst C.base.hom F.baseHom =
      (MorphismOfSchemeFamilies.pulledBackDatumObjIso F E i).hom.left ≫
        pullback.fst (E.obj (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) ≫
        C.proj (F.familyHom.s₀ i) := by
  have h1 : (((MorphismOfSchemeFamilies.pullbackFunctor F).functor.mapIso C.isoCanonicalDatum ≪≫
        pullbackFunctorCanonicalObjIsoOver F C.base).hom.hom i).left =
      ((Over.pullback (F.familyHom.h₀ i)).map (C.objIso (F.familyHom.s₀ i)).hom).left ≫
        (pulledBackCanonicalObjIsoOver F C.base i).hom.left := by
    rw [Iso.trans_hom, DescentData.comp_hom, Over.comp_left, Functor.mapIso_hom,
      pullbackFunctor_map_hom, isoCanonicalDatum_hom_hom,
      pullbackFunctorCanonicalObjIsoOver_hom_hom]
  have h2 : (MorphismOfSchemeFamilies.pulledBackDatumObjIso F
      (CanonicalDatum.datum F.targetFamily.f C.base) i).hom.left = 𝟙 _ := rfl
  have h3 : (MorphismOfSchemeFamilies.pulledBackDatumObjIso F E i).hom.left = 𝟙 _ := rfl
  change (ofIsoCanonicalDatum ((Over.pullback F.baseHom).obj C.base)
      ((MorphismOfSchemeFamilies.pullbackFunctor F).functor.mapIso C.isoCanonicalDatum ≪≫
        pullbackFunctorCanonicalObjIsoOver F C.base)).proj i ≫ _ = _
  rw [ofIsoCanonicalDatum_proj, h1]
  dsimp only [ofIsoCanonicalDatum_base, Over.pullback_obj_left, Over.pullback_obj_hom]
  simp only [Category.assoc]
  rw [pulledBackCanonicalObjIsoOver_hom_left_fst_fst F C.base i, h2, Category.id_comp]
  dsimp only [CanonicalDatum.datum, Over.pullback_obj_left, Over.pullback_obj_hom]
  simp only [Over.pullback_map_left, Over.pullback_obj_hom, pullback.lift_fst_assoc,
    Category.assoc]
  rw [C.objIso_hom_left_fst]
  exact (congrArg (· ≫ _) h3).trans (Category.id_comp _) |>.symm

end PulledBack

end Chart

end DescentData

end AlgebraicGeometry

end

end
