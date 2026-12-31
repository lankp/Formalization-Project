/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartSubmodules

/-!
# Every section lies in a quasi-coherent submodule of finite type

Let `X` be a quasi-compact and quasi-separated algebraic space and `F` a quasi-coherent module on
it. A section of `F` over an affine étale chart lies in a quasi-coherent submodule of finite type.
The statement passes from the affine case to `X` by the induction over elementary distinguished
squares.

## Main definitions

* `AlgebraicGeometry.Space.ChartExtensionProperty`: the statement for a space `Y` over `X`, in terms
  of chart submodules.

## Main results

* `AlgebraicGeometry.Space.chartExtensionProperty_id`

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    {F : Modules.{u, u} B S hS X hX}

/-- The chart morphism `chartHomOfYoneda c hc` depends only on the morphism `c`: equal morphisms
give equal chart morphisms, whatever the proofs that they lie over `X`. -/
theorem chartHomOfYoneda_congr {V₀ T : SmallEtale B S hS X}
    {c c' : yoneda.obj T.1.left ⟶ yoneda.obj V₀.1.left} (h : c = c')
    (hc : c ≫ V₀.1.hom = T.1.hom) (hc' : c' ≫ V₀.1.hom = T.1.hom) :
    chartHomOfYoneda c hc = chartHomOfYoneda c' hc' := by
  subst h
  rfl

/-! ### The extension across a quasi-compact open of an affine chart -/

section Extension

variable {V₀ : SmallEtale B S hS X} {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {q : Q ⟶ yoneda.obj V₀.1.left} [Mono q] {Z : SmallEtale B S hS X} {g : Z ⟶ V₀}
  {z : yoneda.obj Z.1.left ⟶ Q} (hz : z ≫ q = yoneda.map g.hom.left)
  (hcov : ∀ (R : SmallEtale B S hS X) (c : R ⟶ V₀) (yR : yoneda.obj R.1.left ⟶ Q),
    yR ≫ q = yoneda.map c.hom.left →
      Sieve.generate (fun R' (d : R' ⟶ R) ↦ ∃ k : R' ⟶ Z, k ≫ g = d ≫ c) ∈
        SmallEtale.topology B S hS X R)
  (D : ChartSubmodule F (q ≫ V₀.1.hom))

include hz in
omit [Mono q] in
/-- The chart `Z` of `V₀` that lifts to `Q` is a chart over `Q`. -/
theorem comp_comp_hom_eq_of_comp_eq : z ≫ q ≫ V₀.1.hom = Z.1.hom := by
  rw [← Category.assoc, hz]
  exact CostructuredArrow.w g.hom

include hz hcov in
/-- A section over `V₀` that restricts into `D` on the chart `Z` covering `Q` restricts into `D` on
every chart of `Q`. -/
private theorem chartRes_chartHomOfYoneda_mem {m : F.val.obj (op V₀)}
    (hm : chartRes F g m ∈ D.obj Z z (comp_comp_hom_eq_of_comp_eq hz)) (T : SmallEtale B S hS X)
    (a : yoneda.obj T.1.left ⟶ Q) (ha : a ≫ q ≫ V₀.1.hom = T.1.hom)
    (ha' : (a ≫ q) ≫ V₀.1.hom = T.1.hom) :
    chartRes F (chartHomOfYoneda (a ≫ q) ha') m ∈ D.obj T a ha := by
  refine D.mem_of_generate a ha (hcov T _ a (yoneda_map_chartHomOfYoneda _ ha').symm)
    fun {T'} d ⟨k, hk⟩ ↦ ?_
  have h := D.map k z _ hm
  rw [modules_map_map] at h ⊢
  rw [hk] at h
  refine D.obj.mem_congr _ ((cancel_mono q).1 ?_) _ _ h
  rw [Category.assoc, hz, ← yoneda_map_comp_left, hk, yoneda_map_comp_left,
    yoneda_map_chartHomOfYoneda, Category.assoc]

include hz hcov in
/-- Let `M` be a finitely generated submodule of the sections over `V₀` that restricts into `D` on
the chart `Z` covering `Q` and spans `D` there.  Then the chart submodule spanned by `M` restricts
to `D` on `Q`. -/
private theorem comap_spanOfChart_obj_eq (hF : IsCartesianOnAffineCharts F)
    (hZ : IsAffine (chartScheme Z)) {M : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))}
    (hM : M.FG) (hMD : ∀ m ∈ M, chartRes F g m ∈ D.obj Z z (comp_comp_hom_eq_of_comp_eq hz))
    (hDM : D.obj Z z (comp_comp_hom_eq_of_comp_eq hz) ≤ chartSpan F g M)
    (T : SmallEtale B S hS X) (a : yoneda.obj T.1.left ⟶ Q) (ha : a ≫ q ≫ V₀.1.hom = T.1.hom) :
    ((ChartSubmodule.spanOfChart hF V₀ M hM).comap q (q ≫ V₀.1.hom) rfl).obj T a ha =
      D.obj T a ha := by
  have ha' : (a ≫ q) ≫ V₀.1.hom = T.1.hom := (Category.assoc _ _ _).trans ha
  refine le_antisymm ?_ fun σ hσ ↦
    ⟨_, generate_affine_mem (hcov T _ a (yoneda_map_chartHomOfYoneda _ ha').symm), ?_⟩
  · rintro σ ⟨R, hR, h⟩
    refine D.loc T a ha σ hR fun {T'} d hd ↦ ?_
    refine (Submodule.span_le.2 ?_) (h d hd : chartRes F d σ ∈ chartSpan F _ M)
    rintro _ ⟨m, hm, rfl⟩
    rw [← chartHomOfYoneda_congr (Category.assoc (yoneda.map d.hom.left) a q)
      ((Category.assoc _ _ _).trans (chartOver_comp d ha))]
    exact chartRes_chartHomOfYoneda_mem hz hcov D (hMD m hm) T' _ (chartOver_comp d ha) _
  · rintro T' _ ⟨T₁, m, -, ⟨⟨T₂, m₂, d₂, ⟨k, hk⟩, rfl⟩, hT₁⟩, rfl⟩
    have hka : yoneda.map (m₂ ≫ k).hom.left ≫ yoneda.map g.hom.left =
        yoneda.map (m₂ ≫ d₂).hom.left ≫ a ≫ q := by
      rw [← yoneda_map_comp_left, Category.assoc, hk, ← Category.assoc, yoneda_map_comp_left,
        yoneda_map_chartHomOfYoneda]
    have heq : yoneda.map (m₂ ≫ d₂).hom.left ≫ a = yoneda.map (m₂ ≫ k).hom.left ≫ z :=
      (cancel_mono q).1 (by rw [Category.assoc, Category.assoc, hz, hka])
    have h := D.obj.mem_congr _ heq _ (heq ▸ chartOver_comp _ ha) (D.map (m₂ ≫ d₂) a ha hσ)
    rw [D.obj_eq_span hF hZ hT₁ (m₂ ≫ k) z (comp_comp_hom_eq_of_comp_eq hz)] at h
    have h' : chartRes F (m₂ ≫ d₂) σ ∈ chartSpan F ((m₂ ≫ k) ≫ g) M := by
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨x, hx, rfl⟩
      exact map_mem_chartSpan F g (m₂ ≫ k) M (hDM hx)
    have h'' := map_mem_chartSpan F _ m _ h'
    rw [modules_map_map] at h''
    refine (chartSpan_congr F (SmallEtale.hom_ext' (yoneda.map_injective ?_)) M).le h''
    rw [yoneda_map_chartHomOfYoneda, yoneda_map_comp_left, yoneda_map_comp_left _ g, hka,
      yoneda_map_comp_left m, Category.assoc]

include hcov in
/-- Let `V₀` be an affine chart of `X`, `Q` a subfunctor of `V₀` covered by one affine chart `Z`,
and `D` a chart submodule over `Q`.  Let `N` be a finitely generated submodule of the sections over
`V₀` that restricts into `D` on `Z`.  Then there is a finitely generated `M ⊇ N` such that the chart
submodule spanned by `M` restricts to `D` on `Q`. -/
private theorem exists_fg_comap_spanOfChart_eq (hF : IsCartesianOnAffineCharts F)
    (hV₀ : IsAffine (chartScheme V₀)) (hZ : IsAffine (chartScheme Z))
    {N : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hN : N.FG)
    (hND : chartSpan F g N ≤ D.obj Z z (comp_comp_hom_eq_of_comp_eq hz)) :
    ∃ (M : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) (hM : M.FG), N ≤ M ∧
      ∀ (T : SmallEtale B S hS X) (a : yoneda.obj T.1.left ⟶ Q)
        (ha : a ≫ q ≫ V₀.1.hom = T.1.hom),
        ((ChartSubmodule.spanOfChart hF V₀ M hM).comap q (q ≫ V₀.1.hom) rfl).obj T a ha =
          D.obj T a ha := by
  have hzc := comp_comp_hom_eq_of_comp_eq hz
  have hspan : D.obj Z z hzc ≤ chartSpan F g ((D.obj Z z hzc).comap (chartRes F g)) := by
    intro σ hσ
    have := mem_chartSpan_of_forall_pullback hF hV₀ hZ g (fun _ : Unit ↦ Z) (fun _ ↦ g)
      (fun _ ↦ hZ) (fun _ ↦ D.obj Z z hzc) (σ := σ) fun _ ↦ by
        have hP : IsAffine (chartScheme (pullback g g)) :=
          SmallEtale.isAffine_of_isPullback_charts (IsPullback.of_hasPullback g g) hV₀ hZ hZ
        refine (D.obj_eq_span hF hZ hP (pullback.fst g g) z hzc).le ?_
        refine D.obj.mem_congr _ ((cancel_mono q).1 ?_) _ _ (D.map (pullback.snd g g) z hzc hσ)
        rw [Category.assoc, Category.assoc, hz, ← yoneda_map_comp_left, ← yoneda_map_comp_left,
          pullback.condition]
    rwa [iInf_const] at this
  obtain ⟨t, ht, hDt⟩ := exists_finset_le_span_image (chartRes F g) (D.fg_obj hF hZ z hzc) hspan
  rw [← chartSpan_span] at hDt
  have hM := (Submodule.fg_span (R := chartRing B S hS X hX V₀) t.finite_toSet).sup hN
  refine ⟨_, hM, le_sup_right, comap_spanOfChart_obj_eq hz hcov D hF hZ hM (fun m hm ↦ ?_)
    (hDt.trans (chartSpan_mono F g le_sup_left))⟩
  exact sup_le (Submodule.span_le.2 ht)
    (fun x hx ↦ hND (map_mem_chartSpan_of_mem F g N hx)) hm

end Extension

/-! ### The étale extension property -/

variable (F) in
/-- The extension property over an étale `π : Y ⟶ X`: every section of `F` over an affine chart of
`Y` lies in a finite type quasi-coherent submodule of `F|_Y`, read on charts ([Stacks, Tag 0829]).
-/
def ChartExtensionProperty {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : Y ⟶ X) : Prop :=
  ∀ (T : SmallEtale B S hS X) (a : yoneda.obj T.1.left ⟶ Y) (ha : a ≫ π = T.1.hom),
    IsAffine (chartScheme T) → ∀ σ : F.val.obj (op T), ∃ D : ChartSubmodule F π, σ ∈ D.obj T a ha

/-- Finitely many sections over affine charts of `Y` lie in one finite type quasi-coherent
submodule as soon as each of them lies in one. -/
theorem ChartExtensionProperty.exists_forall_mem (hF : IsCartesianOnAffineCharts F)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : Y ⟶ X} (hP : ChartExtensionProperty F π)
    {α : Type*} (s : Finset α) (T : α → SmallEtale B S hS X)
    (a : ∀ x, yoneda.obj (T x).1.left ⟶ Y) (ha : ∀ x, a x ≫ π = (T x).1.hom)
    (hT : ∀ x, IsAffine (chartScheme (T x))) (σ : ∀ x, F.val.obj (op (T x))) :
    ∃ D : ChartSubmodule F π, ∀ x ∈ s, σ x ∈ D.obj (T x) (a x) (ha x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ChartSubmodule.bot hF π, by simp⟩
  | insert x s _ ih =>
    obtain ⟨D₁, h₁⟩ := hP (T x) (a x) (ha x) (hT x) (σ x)
    obtain ⟨D₂, h₂⟩ := ih
    refine ⟨D₁.sup hF D₂, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact D₁.le_sup_left hF D₂ _ _ _ h₁
    · exact D₁.le_sup_right hF D₂ _ _ _ (h₂ y hy)

/-- A section over an affine chart is a combination of the restrictions of finitely many sections
over a larger affine chart, `F` being cartesian on affine charts. -/
theorem exists_finset_mem_span_chartRes (hF : IsCartesianOnAffineCharts F)
    {T T' : SmallEtale B S hS X} (hT : IsAffine (chartScheme T)) (hT' : IsAffine (chartScheme T'))
    (κ : T' ⟶ T) (x : F.val.obj (op T')) :
    ∃ t : Finset (F.val.obj (op T)),
      x ∈ Submodule.span (chartRing B S hS X hX T') (chartRes F κ '' (t : Set _)) := by
  obtain ⟨t, -, ht⟩ := exists_finset_le_span_image (chartRes F κ) (s := Set.univ)
    (Submodule.fg_span_singleton x) <| by
      rw [Set.image_univ]
      exact le_top.trans
        ((surjective_sectionsBaseChange_iff F κ).1 (hF T T' hT hT' κ).2).ge
  exact ⟨t, ht (Submodule.mem_span_singleton_self x)⟩

/-- An affine algebraic space `Y` étale over `X` is an étale chart of `X`. -/
theorem exists_affineChart_iso {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : Y ⟶ X}
    (hπ : IsEtale B S hS π) (hY : IsAffineSpace B S hS Y) :
    ∃ (T₀ : SmallEtale B S hS X) (e : Y ≅ yoneda.obj T₀.1.left),
      IsAffine (chartScheme T₀) ∧ e.hom ≫ T₀.1.hom = π := by
  obtain ⟨V₀, hV₀, ⟨e⟩⟩ := hY
  exact ⟨⟨CostructuredArrow.mk (e.inv ≫ π), (isEtale_iff_presheaf_of_yoneda B S hS _).1
    (isEtale_comp B S hS (isEtale_of_isIso B S hS e.inv) hπ)⟩, e, hV₀, e.hom_inv_id_assoc π⟩

/-- The extension property holds over an affine algebraic space étale over `X`. -/
theorem chartExtensionProperty_of_isAffineSpace (hF : IsCartesianOnAffineCharts F)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : Y ⟶ X) (hπ : IsEtale B S hS π)
    (hY : IsAffineSpace B S hS Y) : ChartExtensionProperty F π := by
  obtain ⟨T₀, e, hT₀, he⟩ := exists_affineChart_iso hπ hY
  intro T a ha hT σ
  have hc : (a ≫ e.hom) ≫ T₀.1.hom = T.1.hom := by rw [Category.assoc, he, ha]
  obtain ⟨t, ht⟩ := exists_finset_mem_span_chartRes hF hT₀ hT (chartHomOfYoneda _ hc) σ
  have hM := Submodule.fg_span (R := chartRing B S hS X hX T₀) t.finite_toSet
  exact ⟨(ChartSubmodule.spanOfChart hF T₀ _ hM).comap e.hom π he,
    ChartSubmodule.chartSpan_le_spanOfChart hF T₀ _ hM T _ hc ((chartSpan_span F _ _).ge ht)⟩

section Square

variable {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {πW : W ⟶ X} {U : Subfunctor W} {f : V ⟶ W}

/-- Let `D` be a chart submodule over `ψ : Y ⟶ W` and `E` a chart of `T ×_W Y` through which every
chart over `T` and `Y` factors locally.  A section over `T` that restricts into `D` on `E` restricts
into `D` on every chart over `T` and `Y`. -/
private theorem chartRes_mem_of_pullback_cover {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {ψ : Y ⟶ W}
    (D : ChartSubmodule F (ψ ≫ πW)) {T E : SmallEtale B S hS X} {a : yoneda.obj T.1.left ⟶ W}
    (ha : a ≫ πW = T.1.hom) {e : E ⟶ T} {y : yoneda.obj E.1.left ⟶ Y}
    (hy : y ≫ ψ = yoneda.map e.hom.left ≫ a)
    (hcov : ∀ (R : SmallEtale B S hS X) (c : R ⟶ T) (yR : yoneda.obj R.1.left ⟶ Y),
      yR ≫ ψ = yoneda.map c.hom.left ≫ a →
        Sieve.generate (fun R' (d : R' ⟶ R) ↦ ∃ k : R' ⟶ E, k ≫ e = d ≫ c ∧
          yoneda.map k.hom.left ≫ y = yoneda.map d.hom.left ≫ yR) ∈ SmallEtale.topology B S hS X R)
    {σ : F.val.obj (op T)} (hσ : chartRes F e σ ∈ D.obj E y (chartOver_of_comp_eq ha e hy))
    (T' : SmallEtale B S hS X) (d : T' ⟶ T) (u : yoneda.obj T'.1.left ⟶ Y)
    (hu : u ≫ ψ = yoneda.map d.hom.left ≫ a) :
    chartRes F d σ ∈ D.obj T' u (chartOver_of_comp_eq ha d hu) := by
  refine D.mem_of_generate u _ (hcov T' d u hu) fun {R'} d₂ ⟨k, hk₁, hk₂⟩ ↦ ?_
  have h := D.map k y _ hσ
  rw [modules_map_map, hk₁, ← modules_map_map] at h
  exact D.obj.mem_congr _ hk₂ _ _ h

/-- Let `(U ⊂ W, f : V ⟶ W)` be an elementary distinguished square.  Chart submodules over `U` and
`V` that agree on the charts over both can be glued. -/
private theorem glueCompatible_of_obj_eq {hW : IsAlgebraicSpace B S hS W}
    (h : IsElementaryDistinguishedSquare B S hS hW U f) {DU : ChartSubmodule F (U.ι ≫ πW)}
    {DV : ChartSubmodule F (f ≫ πW)}
    (H : ∀ (R : SmallEtale B S hS X) (u : yoneda.obj R.1.left ⟶ U.toFunctor)
      (v : yoneda.obj R.1.left ⟶ V) (_ : v ≫ f = u ≫ U.ι) (hu : u ≫ U.ι ≫ πW = R.1.hom)
      (hv : v ≫ f ≫ πW = R.1.hom), DU.obj R u hu = DV.obj R v hv) : GlueCompatible DU DV := by
  have key (R : SmallEtale B S hS X) (v₁ v₂ : yoneda.obj R.1.left ⟶ V) (hv : v₁ ≫ f = v₂ ≫ f)
      (hv₁ : v₁ ≫ f ≫ πW = R.1.hom) (hv₂ : v₂ ≫ f ≫ πW = R.1.hom) :
      DV.obj R v₁ hv₁ ≤ DV.obj R v₂ hv₂ := by
    intro σ hσ
    refine DV.mem_of_generate v₂ hv₂
      (generate_mem_of_isElementaryDistinguishedSquare_overlap hW U f h R v₂ v₁ hv.symm)
      fun {R'} g hg ↦ ?_
    have hm := DV.map g v₁ hv₁ hσ
    rcases hg with hg | ⟨u, hu⟩
    · exact DV.obj.mem_congr _ hg.symm _ _ hm
    · have hu' : u ≫ U.ι ≫ πW = R'.1.hom :=
        chartOver_of_comp_eq ((Category.assoc _ _ _).trans hv₂) g hu
      rw [← H R' u (yoneda.map g.hom.left ≫ v₂) (by rw [Category.assoc, hu]) hu' _,
        H R' u (yoneda.map g.hom.left ≫ v₁) (by rw [Category.assoc, hu, hv]) hu' _]
      exact hm
  exact ⟨H, fun R v₁ v₂ hv hv₁ hv₂ ↦
    le_antisymm (key R v₁ v₂ hv hv₁ hv₂) (key R v₂ v₁ hv.symm hv₂ hv₁)⟩

/-- Let `(U ⊂ W, f : V ⟶ W)` be an elementary distinguished square with `V` the affine chart `T₀` of
`X`, and `G` an affine chart of `V ×_W U` through which the charts over `V` and `U` factor locally.
Let `DU` be a chart submodule over `U` and `N` a finitely generated submodule of `F(T₀)` that
restricts into `DU` on `G`.  Then `N` lies in a finitely generated `M` such that `DU` and the chart
submodule spanned by `M` can be glued. -/
private theorem exists_fg_glueCompatible (hF : IsCartesianOnAffineCharts F)
    {hW : IsAlgebraicSpace B S hS W} (h : IsElementaryDistinguishedSquare B S hS hW U f)
    {T₀ : SmallEtale B S hS X} (hT₀ : IsAffine (chartScheme T₀)) (e : V ≅ yoneda.obj T₀.1.left)
    (he : e.hom ≫ T₀.1.hom = f ≫ πW) {G : SmallEtale B S hS X} (hG : IsAffine (chartScheme G))
    {g : G ⟶ T₀} {u : yoneda.obj G.1.left ⟶ U.toFunctor}
    (hu : u ≫ U.ι = yoneda.map g.hom.left ≫ e.inv ≫ f)
    (hcov : ∀ (R : SmallEtale B S hS X) (c : R ⟶ T₀) (yR : yoneda.obj R.1.left ⟶ U.toFunctor),
      yR ≫ U.ι = yoneda.map c.hom.left ≫ e.inv ≫ f →
        Sieve.generate (fun R' (d : R' ⟶ R) ↦ ∃ k : R' ⟶ G, k ≫ g = d ≫ c ∧
          yoneda.map k.hom.left ≫ u = yoneda.map d.hom.left ≫ yR) ∈ SmallEtale.topology B S hS X R)
    (DU : ChartSubmodule F (U.ι ≫ πW)) (hu' : u ≫ U.ι ≫ πW = G.1.hom)
    {N : Submodule (chartRing B S hS X hX T₀) (F.val.obj (op T₀))} (hN : N.FG)
    (hND : chartSpan F g N ≤ DU.obj G u hu') :
    ∃ (M : Submodule (chartRing B S hS X hX T₀) (F.val.obj (op T₀))) (hM : M.FG), N ≤ M ∧
      GlueCompatible DU ((ChartSubmodule.spanOfChart hF T₀ M hM).comap e.hom (f ≫ πW) he) := by
  have hef : (e.inv ≫ f) ≫ πW = T₀.1.hom := by rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hc : pullback.fst U.ι (e.inv ≫ f) ≫ U.ι ≫ πW = pullback.snd U.ι (e.inv ≫ f) ≫ T₀.1.hom := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hef]
  obtain ⟨M, hM, hNM, hMD⟩ := exists_fg_comap_spanOfChart_eq (g := g)
    (q := pullback.snd U.ι (e.inv ≫ f)) (z := pullback.lift u (yoneda.map g.hom.left) hu)
    (pullback.lift_snd _ _ _) (fun R c yR hyR ↦ by
      refine (SmallEtale.topology B S hS X).superset_covering ?_
        (hcov R c (yR ≫ pullback.fst U.ι (e.inv ≫ f)) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, hyR]))
      rw [Sieve.generate_le_iff]
      exact fun R' d ⟨k, hk, _⟩ ↦ ⟨R', 𝟙 _, d, ⟨k, hk⟩, Category.id_comp _⟩)
    (DU.comap (pullback.fst U.ι (e.inv ≫ f)) _ hc) hF hT₀ hG hN
    fun x hx ↦ DU.obj.mem_congr _ (pullback.lift_fst _ _ _).symm _ _ (hND hx)
  refine ⟨M, hM, hNM, glueCompatible_of_obj_eq h fun R u v huv hu hv ↦ ?_⟩
  have hw : u ≫ U.ι = (v ≫ e.hom) ≫ e.inv ≫ f := by simp [huv]
  have := hMD R (pullback.lift u (v ≫ e.hom) hw) (by
    rw [pullback.lift_snd_assoc, Category.assoc, he, hv])
  rw [ChartSubmodule.comap_obj, ChartSubmodule.comap_obj] at this
  refine (DU.obj.congr R (pullback.lift_fst _ _ _).symm hu
    (by rw [pullback.lift_fst, hu])).trans (this.symm.trans ?_)
  exact (ChartSubmodule.spanOfChart hF T₀ M hM).obj.congr R (pullback.lift_snd _ _ _) _
    ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) he).trans hv))

/-- Let `(U ⊂ W, f : V ⟶ W)` be an elementary distinguished square over `X` with `W`
quasi-separated, `U` quasi-compact and `V` affine.  If the extension property holds over `U`, it
holds over `W`. -/
theorem chartExtensionProperty_of_isElementaryDistinguishedSquare (hF : IsCartesianOnAffineCharts F)
    (hW : IsAlgebraicSpace B S hS W) (hWqs : IsAbsolutelyQuasiSeparated B S hS W) (πW : W ⟶ X)
    (U : Subfunctor W) (f : V ⟶ W) (h : IsElementaryDistinguishedSquare B S hS hW U f)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (hπV : IsEtale B S hS (f ≫ πW))
    (hV : IsAffineSpace B S hS V) (hPU : ChartExtensionProperty F (U.ι ≫ πW)) :
    ChartExtensionProperty F πW := by
  have hVqc : IsQuasiCompactSpace B S hS V := hV.isQuasiCompactSpace
  obtain ⟨T₀, e, hT₀, he⟩ := exists_affineChart_iso hπV hV
  have hι : IsEtale B S hS U.ι := isEtale_of_isOpenImmersion B S hS h.isOpenSubspace.2
  intro T a ha hT σ
  obtain ⟨E₁, e₁, y₁, hE₁, hy₁, hcov₁⟩ :=
    exists_affine_pullback_cover hW hWqs h.isOpenSubspace.1 hUqc U.ι hι T inferInstance a
  obtain ⟨E₂, e₂, y₂, hE₂, hy₂, hcov₂⟩ :=
    exists_affine_pullback_cover hW hWqs h.isAlgebraicSpace hVqc f h.isEtale T inferInstance a
  obtain ⟨G, g, u, hG, hu, hcov⟩ := exists_affine_pullback_cover hW hWqs h.isOpenSubspace.1
    hUqc U.ι hι T₀ inferInstance (e.inv ≫ f)
  have hc : (y₂ ≫ e.hom) ≫ T₀.1.hom = E₂.1.hom := by
    rw [Category.assoc, he, chartOver_of_comp_eq ha e₂ hy₂]
  obtain ⟨t, ht⟩ := exists_finset_mem_span_chartRes hF hT₀ hE₂ (chartHomOfYoneda _ hc)
    (chartRes F e₂ σ)
  have hu' := chartOver_of_comp_eq (by rw [Category.assoc, ← he, e.inv_hom_id_assoc]) g hu
  obtain ⟨D₁, hD₁⟩ := hPU E₁ y₁ (chartOver_of_comp_eq ha e₁ hy₁) hE₁ (chartRes F e₁ σ)
  obtain ⟨D₂, hD₂⟩ := hPU.exists_forall_mem hF t (fun _ ↦ G) (fun _ ↦ u) (fun _ ↦ hu')
    (fun _ ↦ hG) (fun x ↦ chartRes F g x)
  obtain ⟨M, hM, htM, hDM⟩ := exists_fg_glueCompatible hF h hT₀ e he hG hu hcov (D₁.sup hF D₂) hu'
    (Submodule.fg_span t.finite_toSet) (by
      rw [chartSpan_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact D₁.le_sup_right hF D₂ _ _ _ (hD₂ x hx))
  refine ⟨ChartSubmodule.glue
    (fun T a ↦ generate_mem_of_isElementaryDistinguishedSquare hW U f h T a) hDM,
    chartRes_mem_of_pullback_cover _ ha hy₁ hcov₁ (D₁.le_sup_left hF D₂ _ _ _ hD₁),
    chartRes_mem_of_pullback_cover _ ha hy₂ hcov₂ ?_⟩
  exact ChartSubmodule.chartSpan_le_spanOfChart hF T₀ M hM _ _ hc
    (chartSpan_mono F _ htM ((chartSpan_span F _ _).ge ht))

end Square

/-! ### The étale extension property on a quasi-compact quasi-separated algebraic space -/

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- Let `X` be a quasi-compact and quasi-separated algebraic space and `F` a quasi-coherent module
on it.  Every section of `F` over an affine étale chart lies in a quasi-coherent submodule of finite
type. -/
theorem chartExtensionProperty_id
    (hqc : IsQuasiCompactSpace B S hS X) (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (hF : IsCartesianOnAffineCharts F) : ChartExtensionProperty F (𝟙 X) :=
  qcqs_induction_on_self B S hS ⟨X, hX⟩ hqc hqs (fun _ π ↦ ChartExtensionProperty F π)
    (fun V hV ↦ chartExtensionProperty_of_isAffineSpace hF V.1.hom.hom V.2 hV)
    (fun W V U f hf hsq _ hWqs hUqc hVaff hPU _ _ ↦
      chartExtensionProperty_of_isElementaryDistinguishedSquare hF W.1.left.property hWqs
        W.1.hom.hom U f hsq hUqc (by rw [hf]; exact V.2) hVaff hPU)

end AlgebraicGeometry.Space

end
