/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityRestrictionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FamilyBaseRestriction
public import SchemeTheory.Descent.FamilyEffectivityChartRigidity
public import SchemeTheory.Descent.PulledBackDatumComposition

/-!
# Charts of a descent datum over nested opens of the base

Let `D` be a descent datum for an fpqc covering family with target `S`, and let `V ≤ U` be opens of
`S`. The restriction to `V` of the restriction of `D` to `U` is the restriction of `D` to `V`.  So
for charts of the restrictions of `D` to `U` and to `V`, the scheme over `V` is the part over `V` of
the scheme over `U`, compatibly with the projections.

## Main definitions

* `AlgebraicGeometry.MorphismOfSchemeFamilies.ofRestrictBaseLE`: the morphism between the
  restrictions of a family to two nested opens.
* `AlgebraicGeometry.DescentData.restrictBaseLEIso`: the restriction of a descent datum in two
  steps.

## Main results

* `AlgebraicGeometry.DescentData.exists_isPullback_restrictBase`: the morphism between the schemes
  of charts over two nested opens.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

variable {S : Scheme.{u}}

/-! ### The inverse of `pullbackCompObjIso` -/

/-- The inverse of `pullbackCompObjIso` preserves the projection to `W`. -/
@[reassoc]
lemma pullbackCompObjIso_inv_left_fst_fst (W : Over S) {X Y : Scheme.{u}}
    (a : X ⟶ Y) (g : Y ⟶ S) (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjIso W a g b hw).inv.left ≫
        pullback.fst (pullback.snd W.hom g) a ≫ pullback.fst W.hom g =
      pullback.fst W.hom b := by
  rw [← pullbackCompObjIso_hom_left_fst W a g b hw, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id, Over.id_left, Category.id_comp]

/-- The inverse of `pullbackCompObjIso`, followed by the projection to `Y`, is the second
projection followed by `a`. -/
@[reassoc]
lemma pullbackCompObjIso_inv_left_fst_snd (W : Over S) {X Y : Scheme.{u}}
    (a : X ⟶ Y) (g : Y ⟶ S) (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjIso W a g b hw).inv.left ≫
        pullback.fst (pullback.snd W.hom g) a ≫ pullback.snd W.hom g =
      pullback.snd W.hom b ≫ a := by
  rw [pullback.condition, ← Category.assoc]
  congr 1
  simpa only [Over.pullback_obj_hom] using Over.w (pullbackCompObjIso W a g b hw).inv

/-! ### Restriction to nested opens -/

/-- The morphism between the restrictions of a family to opens `V ≤ U`, given by the inclusions
of the preimages. -/
abbrev PreZeroHypercover.restrictBaseHomOver (𝒰 : PreZeroHypercover.{u} S) {V U : S.Opens}
    (h : V ≤ U) :
    (PreZeroHypercover.restrictBase 𝒰 V).HomOver (PreZeroHypercover.restrictBase 𝒰 U)
      (S.homOfLE h) where
  s₀ i := i
  h₀ i := (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)
  w₀ i := (morphismRestrict_homOfLE (𝒰.f i) V U h).symm

/-- The morphism of families between the restrictions of a family to opens `V ≤ U`. -/
abbrev MorphismOfSchemeFamilies.ofRestrictBaseLE (𝒰 : PreZeroHypercover.{u} S) {V U : S.Opens}
    (h : V ≤ U) : MorphismOfSchemeFamilies.{u} :=
  MorphismOfSchemeFamilies.ofHomOver (PreZeroHypercover.restrictBase 𝒰 V)
    (PreZeroHypercover.restrictBase 𝒰 U) (S.homOfLE h)
    (PreZeroHypercover.restrictBaseHomOver 𝒰 h)

/-- The morphism from the restriction of a family to an open `V` to the family, for given
morphisms `a i` from the preimages of `V`. These can be the inclusions or composites of two
inclusions. -/
abbrev MorphismOfSchemeFamilies.ofRestrictBaseAux (𝒰 : PreZeroHypercover.{u} S) (V : S.Opens)
    (a : ∀ i, ((𝒰.f i) ⁻¹ᵁ V).toScheme ⟶ 𝒰.X i)
    (wa : ∀ i, a i ≫ 𝒰.f i = ((𝒰.f i) ∣_ V) ≫ V.ι) : MorphismOfSchemeFamilies.{u} where
  sourceBase := V.toScheme
  targetBase := S
  sourceFamily := PreZeroHypercover.restrictBase 𝒰 V
  targetFamily := 𝒰
  baseHom := V.ι
  familyHom := { s₀ := fun i ↦ i, h₀ := a, w₀ := wa }

/-! ### Comparison of charts -/

/-- If the scheme of one chart for an fpqc covering family is the base change of a scheme `Y`
along a morphism from the base, so is that of every other chart, compatibly with the projections. -/
lemma DescentData.Chart.exists_isPullback_comp {B : Scheme.{u}} {𝒱 : PreZeroHypercover.{u} B}
    (h𝒱 : Presieve.ofArrows 𝒱.X 𝒱.f ∈ Scheme.fpqcPrecoverage B) {D' : DescentData 𝒱.f}
    (CV C' : D'.Chart) {Y W : Scheme.{u}} (p : C'.base.left ⟶ Y) (g : B ⟶ W) (q : Y ⟶ W)
    (hsq : IsPullback p C'.base.hom q g) :
    ∃ r : CV.base.left ⟶ Y, IsPullback r CV.base.hom q g ∧
      ∀ i, CV.proj i ≫ r = C'.proj i ≫ p := by
  have hw := Over.w (DescentData.Chart.isoOfCharts h𝒱 CV C').hom
  have hiso : IsIso (DescentData.Chart.isoOfCharts h𝒱 CV C').hom.left :=
    (Over.forget B).map_isIso (DescentData.Chart.isoOfCharts h𝒱 CV C').hom
  refine ⟨(DescentData.Chart.isoOfCharts h𝒱 CV C').hom.left ≫ p, ?_, fun i ↦ ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩
      (asIso (DescentData.Chart.isoOfCharts h𝒱 CV C').hom.left ≪≫ hsq.isoPullback) ?_ ?_
    · rw [Category.assoc, hsq.w, ← Category.assoc, hw]
    · rw [Iso.trans_hom, Category.assoc, hsq.isoPullback_hom_fst, asIso_hom]
    · rw [Iso.trans_hom, Category.assoc, hsq.isoPullback_hom_snd, asIso_hom, hw]
  · rw [← Category.assoc, DescentData.Chart.proj_comp_isoOfCharts_hom]

section Restriction

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pulledBackDatum
  MorphismOfSchemeFamilies.ofRestrictBase MorphismOfSchemeFamilies.pullbackFunctor
  CategoryTheory.PreZeroHypercover.HomOver.comp

/-- The restriction to `V` of the restriction of a descent datum to `U` is its restriction to
`V`. -/
abbrev DescentData.restrictBaseLEIso (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    {V U : S.Opens} (h : V ≤ U) :=
  pulledBackDatumCompIso (PreZeroHypercover.restrictBaseHomOver 𝒰 h)
    (ofRestrictBase 𝒰 U).familyHom (S.homOfLE_ι h) D

/-- A morphism between the components of the restrictions to `V` and to `U` which is compatible with
the projections is given by the isomorphism `restrictBaseLEIso`. -/
private lemma eq_restrictBaseLEIso_inv_comp_fst (𝒰 : PreZeroHypercover.{u} S)
    (D : DescentData 𝒰.f) {V U : S.Opens} (h : V ≤ U) (i : 𝒰.I₀)
    (k : pullback (D.obj i).hom
          ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι) ⟶
        pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι))
    (hk₁ : k ≫ pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      pullback.fst (D.obj i).hom
        ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι))
    (hk₂ : k ≫ pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      pullback.snd (D.obj i).hom
          ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι) ≫
        (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)) :
    k = ((DescentData.restrictBaseLEIso 𝒰 D h).inv.hom i).left ≫
      pullback.fst ((pulledBackDatum (ofRestrictBase 𝒰 U) D).obj i).hom
        ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)) :=
  pullback.hom_ext
    (hk₁.trans ((Category.assoc _ _ _).trans (pullbackCompObjIso_inv_left_fst_fst (D.obj i)
      ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)) (((𝒰.f i) ⁻¹ᵁ U).ι) _ rfl)).symm)
    (hk₂.trans ((Category.assoc _ _ _).trans (pullbackCompObjIso_inv_left_fst_snd (D.obj i)
      ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)) (((𝒰.f i) ⁻¹ᵁ U).ι) _ rfl)).symm)

/-- The statement of `exists_isPullback_restrictBase` for the composites of two inclusions. -/
lemma DescentData.exists_isPullback_restrictBase_comp (𝒰 : PreZeroHypercover.{u} S)
    (D : DescentData 𝒰.f) {V U : S.Opens} (h : V ≤ U)
    (CU : (pulledBackDatum (ofRestrictBase 𝒰 U) D).Chart)
    (hV : Presieve.ofArrows (PreZeroHypercover.restrictBase 𝒰 V).X
      (PreZeroHypercover.restrictBase 𝒰 V).f ∈ Scheme.fpqcPrecoverage V.toScheme)
    (CV : (pulledBackDatum (ofHomOver (PreZeroHypercover.restrictBase 𝒰 V) 𝒰 V.ι
      ((PreZeroHypercover.restrictBaseHomOver 𝒰 h).comp
        (ofRestrictBase 𝒰 U).familyHom (S.homOfLE_ι h))) D).Chart) :
    ∃ r : CV.base.left ⟶ CU.base.left,
      IsPullback r CV.base.hom CU.base.hom (S.homOfLE h) ∧
      ∀ (i : 𝒰.I₀) (k : pullback (D.obj i).hom
            ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι) ⟶
          pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι)),
        k ≫ pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
          pullback.fst (D.obj i).hom
            ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι) →
        k ≫ pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
          pullback.snd (D.obj i).hom
              ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι) ≫
            (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) →
        CV.proj i ≫ r = k ≫ CU.proj i := by
  obtain ⟨r, hr, hrproj⟩ := DescentData.Chart.exists_isPullback_comp hV CV
    (DescentData.Chart.ofIso (DescentData.restrictBaseLEIso 𝒰 D h)
      (DescentData.Chart.pulledBack (ofRestrictBaseLE 𝒰 h) CU))
    (pullback.fst CU.base.hom (S.homOfLE h)) (S.homOfLE h) CU.base.hom
    (IsPullback.of_hasPullback CU.base.hom (S.homOfLE h))
  refine ⟨r, hr, fun i k hk₁ hk₂ ↦ ?_⟩
  have hid : ∀ {Z : Scheme.{u}}
      (p : ((pulledBackDatum (ofRestrictBaseLE 𝒰 h)
        (pulledBackDatum (ofRestrictBase 𝒰 U) D)).obj i).left ⟶ Z),
      (pulledBackDatumObjIso (ofRestrictBaseLE 𝒰 h)
        (pulledBackDatum (ofRestrictBase 𝒰 U) D) i).hom.left ≫ p = p :=
    fun p ↦ Category.id_comp p
  refine (hrproj i).trans <|
    (eq_whisker (DescentData.Chart.ofIso_proj (DescentData.restrictBaseLEIso 𝒰 D h)
      (DescentData.Chart.pulledBack (ofRestrictBaseLE 𝒰 h) CU) i) _).trans <|
    (Category.assoc _ _ _).trans <|
    (whisker_eq _ (DescentData.Chart.pulledBack_proj (ofRestrictBaseLE 𝒰 h) CU i)).trans ?_
  rw [hid, eq_restrictBaseLEIso_inv_comp_fst 𝒰 D h i k hk₁ hk₂]
  exact (Category.assoc _ _ _).symm

/-- For charts of the restrictions of a descent datum to opens `V ≤ U`, the scheme over `V` is
the part over `V` of the scheme over `U`. The morphism between them is compatible with the
projections of the charts and the morphisms `k` between the components of the restrictions. -/
lemma DescentData.exists_isPullback_restrictBase (𝒰 : PreZeroHypercover.{u} S)
    (D : DescentData 𝒰.f) {V U : S.Opens} (h : V ≤ U)
    (CU : (pulledBackDatum (ofRestrictBase 𝒰 U) D).Chart)
    (a : ∀ i, ((𝒰.f i) ⁻¹ᵁ V).toScheme ⟶ 𝒰.X i)
    (wa : ∀ i, a i ≫ 𝒰.f i = ((𝒰.f i) ∣_ V) ≫ V.ι)
    (ha : a = fun i ↦ (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) ≫ ((𝒰.f i) ⁻¹ᵁ U).ι)
    (hV : Presieve.ofArrows (PreZeroHypercover.restrictBase 𝒰 V).X
      (PreZeroHypercover.restrictBase 𝒰 V).f ∈ Scheme.fpqcPrecoverage V.toScheme)
    (CV : (pulledBackDatum (ofRestrictBaseAux 𝒰 V a wa) D).Chart) :
    ∃ r : CV.base.left ⟶ CU.base.left,
      IsPullback r CV.base.hom CU.base.hom (S.homOfLE h) ∧
      ∀ (i : 𝒰.I₀)
        (k : pullback (D.obj i).hom (a i) ⟶ pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι)),
        k ≫ pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
          pullback.fst (D.obj i).hom (a i) →
        k ≫ pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
          pullback.snd (D.obj i).hom (a i) ≫
            (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) →
        CV.proj i ≫ r = k ≫ CU.proj i := by
  subst ha
  exact DescentData.exists_isPullback_restrictBase_comp 𝒰 D h CU hV CV

end Restriction

end AlgebraicGeometry

end

end
