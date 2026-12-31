/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.AffineCharts

/-!
# Morphisms of finite presentation over a limit

Let `D` be a cofiltered system of algebraic spaces with affine transition morphisms, `r : Y ⟶ D i`
a quasi-compact and quasi-separated algebraic space and `a : Z ⟶ D i` one locally of finite
presentation. Morphisms over `D i` from the base change of `Y` to the limit to `Z` are defined on
the base change to a stage, and two that agree on the limit agree on a stage.

## Main definitions

* `AlgebraicGeometry.Space.pullbackToStage`, `AlgebraicGeometry.Space.pullbackTransition`: the
  morphisms from the base changes of `Y` to the limit and to a later stage to that to a stage.

## Main results

* `AlgebraicGeometry.Space.exists_fst_comp_eq`: equality holds on a stage.
* `AlgebraicGeometry.Space.exists_pullbackToStage_comp_eq`: a morphism is defined on a stage.

## References

* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type u} [Category.{u} I]
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i j k : I} {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The base changes to the stages -/

/-- The morphism from the base change of `Y` to the limit to that to a stage. -/
noncomputable def pullbackToStage (r : Y ⟶ D.obj i) (e : j ⟶ i) :
    pullback r (limit.π D i) ⟶ pullback r (D.map e) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ limit.π D j)
    (by rw [Category.assoc, limit.w]; exact pullback.condition)

/-- `pullbackToStage` over `Y`. -/
@[reassoc (attr := simp)]
theorem pullbackToStage_fst (r : Y ⟶ D.obj i) (e : j ⟶ i) :
    pullbackToStage r e ≫ pullback.fst r (D.map e) = pullback.fst r (limit.π D i) :=
  pullback.lift_fst _ _ _

/-- `pullbackToStage` over the stage. -/
@[reassoc (attr := simp)]
theorem pullbackToStage_snd (r : Y ⟶ D.obj i) (e : j ⟶ i) :
    pullbackToStage r e ≫ pullback.snd r (D.map e) = pullback.snd r (limit.π D i) ≫ limit.π D j :=
  pullback.lift_snd _ _ _

/-- The morphism from the base change of `Y` to a later stage to that to a stage. -/
noncomputable def pullbackTransition (r : Y ⟶ D.obj i) (e : j ⟶ i) (e' : k ⟶ j) :
    pullback r (D.map (e' ≫ e)) ⟶ pullback r (D.map e) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map e')
    (by rw [Category.assoc, ← D.map_comp]; exact pullback.condition)

/-- `pullbackTransition` over `Y`. -/
@[reassoc (attr := simp)]
theorem pullbackTransition_fst (r : Y ⟶ D.obj i) (e : j ⟶ i) (e' : k ⟶ j) :
    pullbackTransition r e e' ≫ pullback.fst r (D.map e) = pullback.fst r (D.map (e' ≫ e)) :=
  pullback.lift_fst _ _ _

/-- `pullbackTransition` over the stages. -/
@[reassoc (attr := simp)]
theorem pullbackTransition_snd (r : Y ⟶ D.obj i) (e : j ⟶ i) (e' : k ⟶ j) :
    pullbackTransition r e e' ≫ pullback.snd r (D.map e) =
      pullback.snd r (D.map (e' ≫ e)) ≫ D.map e' :=
  pullback.lift_snd _ _ _

/-- The base changes to the stages form a system. -/
@[reassoc]
theorem pullbackToStage_comp_pullbackTransition (r : Y ⟶ D.obj i) (e : j ⟶ i) (e' : k ⟶ j) :
    pullbackToStage r (e' ≫ e) ≫ pullbackTransition r e e' = pullbackToStage r e := by
  apply pullback.hom_ext <;> simp [limit.w]

variable [IsCofiltered I] (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D)

/-! ### Equality -/

include hD hAffine hconv in
/-- Let `Y ⟶ D i` be quasi-compact and `Z ⟶ G` locally of finite presentation. Two morphisms
`Y ⟶ Z` over `G` that agree on the base change of `Y` to the limit agree on that to a stage. -/
theorem exists_fst_comp_eq {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (hG : IsAlgebraicSpace B S hS G) (r : Y ⟶ D.obj i)
    (b : D.obj i ⟶ G) (a : Z ⟶ G) (ha : IsLocallyOfFinitePresentation B S hS a) (f g : Y ⟶ Z)
    (hf : f ≫ a = r ≫ b) (hg : g ≫ a = r ≫ b)
    (hfg : pullback.fst r (limit.π D i) ≫ f = pullback.fst r (limit.π D i) ≫ g) :
    ∃ (j : I) (e : j ⟶ i), pullback.fst r (D.map e) ≫ f = pullback.fst r (D.map e) ≫ g := by
  obtain ⟨U, q, hs, he⟩ := exists_affine_etale_atlas B S hS hY hYqc
  obtain ⟨C, ⟨L⟩⟩ := AffineChartSystem.exists_limitBridge hAffine hconv U (q ≫ r)
  have h : pullback.snd (limit.π D i) (q ≫ r) ≫ q ≫ f =
      pullback.snd (limit.π D i) (q ≫ r) ≫ q ≫ g := by
    simpa only [pullback.lift_fst_assoc, Category.assoc] using
      congrArg (pullback.lift (f := r) (g := limit.π D i) (pullback.snd (limit.π D i) (q ≫ r) ≫ q)
        (pullback.fst _ _) (by rw [Category.assoc]; exact pullback.condition.symm) ≫ ·) hfg
  obtain ⟨j, hj⟩ := C.exists_baseMap_comp_eq L hG b hZ a ha (q ≫ f) (q ≫ g)
    (by rw [Category.assoc, hf, Category.assoc]) (by rw [Category.assoc, hg, Category.assoc]) h
  refine ⟨j.left, j.hom, hom_ext_of_surjective_etale_atlas B S hS
    (isAlgebraicSpace_pullback B S hS r (D.map j.hom) hY (hD j.left) (hD i)) hZ.isSheaf
    (C.toPullback j) (MorphismProperty.of_isPullback (C.isPullback_toPullback j) hs)
    (MorphismProperty.of_isPullback (C.isPullback_toPullback j) he) _ _ ?_⟩
  rwa [C.toPullback_fst_assoc, C.toPullback_fst_assoc]

include hD hAffine hconv in
/-- Let `Z ⟶ D i` be locally of finite presentation and the base change of `Y` to a stage
quasi-compact. Two morphisms over `D i` from this base change to `Z` that agree on the limit agree
on a later stage. -/
theorem exists_pullbackTransition_comp_eq (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (r : Y ⟶ D.obj i) (e : j ⟶ i)
    (hYj : IsQuasiCompactSpace B S hS (pullback r (D.map e))) (a : Z ⟶ D.obj i)
    (ha : IsLocallyOfFinitePresentation B S hS a) (f g : pullback r (D.map e) ⟶ Z)
    (hf : f ≫ a = pullback.fst _ _ ≫ r) (hg : g ≫ a = pullback.fst _ _ ≫ r)
    (hfg : pullbackToStage r e ≫ f = pullbackToStage r e ≫ g) :
    ∃ (k : I) (e' : k ⟶ j), pullbackTransition r e e' ≫ f = pullbackTransition r e e' ≫ g := by
  let s := pullback.snd r (D.map e)
  have h : pullback.fst s (limit.π D j) ≫ f = pullback.fst s (limit.π D j) ≫ g := by
    obtain ⟨m, hm⟩ : ∃ m, m ≫ pullbackToStage r e = pullback.fst s (limit.π D j) := by
      refine ⟨pullback.lift (f := r) (g := limit.π D i)
        (pullback.fst s (limit.π D j) ≫ pullback.fst _ _) (pullback.snd _ _) (by
          rw [Category.assoc, pullback.condition, ← limit.w D e, ← pullback.condition_assoc]),
        pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, pullbackToStage_fst, pullback.lift_fst]
      · rw [Category.assoc, pullbackToStage_snd, pullback.lift_snd_assoc, pullback.condition]
    rw [← hm, Category.assoc, Category.assoc, hfg]
  obtain ⟨k, e', hk⟩ := exists_fst_comp_eq hD hAffine hconv
    (isAlgebraicSpace_pullback B S hS r (D.map e) hY (hD j) (hD i)) hYj hZ (hD i) s (D.map e) a ha
    f g (hf.trans pullback.condition) (hg.trans pullback.condition) h
  have hd : pullback.lift (f := s) (g := D.map e') (pullbackTransition r e e')
      (pullback.snd _ _) (pullbackTransition_snd r e e') ≫ pullback.fst s (D.map e') =
      pullbackTransition r e e' := pullback.lift_fst _ _ _
  exact ⟨k, e', by rw [← hd, Category.assoc, Category.assoc, hk]⟩

/-! ### Existence -/

section Existence

variable {U : BigAffineFppf B S hS} {q : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U) ⟶ Y}
  {r : Y ⟶ D.obj i} (C : AffineChartSystem B S hS i D U (q ≫ r))

omit [IsCofiltered I] in
/-- A point of the chart of a stage over a point of the limit, on `D i`. -/
theorem comp_baseMap_comp {j : Over i} {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (x : T ⟶ yoneda.obj (C.siteDiagram.obj j)) (y : T ⟶ limit D)
    (h : x ≫ C.stageMap j = y ≫ limit.π D j.left) :
    (x ≫ C.baseMap j ≫ q) ≫ r = y ≫ limit.π D i := by
  rw [Category.assoc, Category.assoc, ← (C.isPullback j).w, reassoc_of% h, limit.w]

omit [IsCofiltered I] in
/-- Let `g` be a morphism on the chart of a stage that is given by `f` over the limit. On a point
of the chart over a point of the limit, `g` is given by `f`. -/
theorem comp_eq_lift_comp {j : Over i} {g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z}
    {f : pullback r (limit.π D i) ⟶ Z}
    (hgf : (C.isPullback j).lift (pullback.fst (limit.π D i) (q ≫ r) ≫ limit.π D j.left)
        (pullback.snd _ _) (by rw [Category.assoc, limit.w]; exact pullback.condition) ≫ g =
      pullback.lift (pullback.snd (limit.π D i) (q ≫ r) ≫ q) (pullback.fst _ _)
        (by rw [Category.assoc]; exact pullback.condition.symm) ≫ f)
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : T ⟶ yoneda.obj (C.siteDiagram.obj j))
    (y : T ⟶ limit D) (h : x ≫ C.stageMap j = y ≫ limit.π D j.left) :
    x ≫ g = pullback.lift (x ≫ C.baseMap j ≫ q) y (comp_baseMap_comp C x y h) ≫ f := by
  let m : T ⟶ pullback (limit.π D i) (q ≫ r) := pullback.lift y (x ≫ C.baseMap j)
    (by simpa only [Category.assoc] using (comp_baseMap_comp C x y h).symm)
  have hm : m ≫ (C.isPullback j).lift (pullback.fst (limit.π D i) (q ≫ r) ≫ limit.π D j.left)
      (pullback.snd _ _) (by rw [Category.assoc, limit.w]; exact pullback.condition) = x := by
    refine (C.isPullback j).hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, pullback.lift_fst_assoc, h]
    · rw [Category.assoc, IsPullback.lift_snd, pullback.lift_snd]
  have hm' : m ≫ pullback.lift (pullback.snd (limit.π D i) (q ≫ r) ≫ q) (pullback.fst _ _)
      (by rw [Category.assoc]; exact pullback.condition.symm) =
      pullback.lift (x ≫ C.baseMap j ≫ q) y (comp_baseMap_comp C x y h) := by
    apply pullback.hom_ext <;> simp [m]
  calc x ≫ g = (m ≫ _) ≫ g := by rw [hm]
    _ = m ≫ _ ≫ f := by rw [Category.assoc, hgf]
    _ = _ := by rw [← Category.assoc, hm']

omit [IsCofiltered I] in
/-- If `g` equalizes the kernel pair of the chart of a stage over a later stage, then the chart of
the later stage does. -/
theorem equalizes_of_fst_comp_eq {j k : Over i} (h : k ⟶ j)
    {g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z}
    (hg : pullback.fst (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j)
        (D.map h.left) ≫ pullback.fst _ _ ≫ g =
      pullback.fst (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j)
        (D.map h.left) ≫ pullback.snd _ _ ≫ g) :
    pullback.fst (C.toPullback k) (C.toPullback k) ≫ yoneda.map (C.siteDiagram.map h) ≫ g =
      pullback.snd (C.toPullback k) (C.toPullback k) ≫ yoneda.map (C.siteDiagram.map h) ≫ g := by
  let m := yoneda.map (C.siteDiagram.map h)
  have hb : m ≫ C.toPullback j ≫ pullback.fst _ _ = C.toPullback k ≫ pullback.fst _ _ := by
    rw [C.toPullback_fst, C.toPullback_fst, ← Category.assoc]
    exact congrArg (· ≫ q) (C.baseMap_naturality h)
  have hs : m ≫ C.toPullback j ≫ pullback.snd _ _ =
      C.toPullback k ≫ pullback.snd _ _ ≫ D.map h.left := by
    rw [C.toPullback_snd, C.toPullback_snd_assoc]
    exact C.stageMap_naturality h
  let v : pullback (C.toPullback k) (C.toPullback k) ⟶
      pullback (C.toPullback j) (C.toPullback j) :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _ ≫ m) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, hb, pullback.condition_assoc]
      · simp only [Category.assoc, hs, pullback.condition_assoc])
  have hv₁ : v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd _ _ = pullback.snd _ _ ≫ m := pullback.lift_snd _ _ _
  have hv : v ≫ pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j =
      (pullback.fst (C.toPullback k) (C.toPullback k) ≫ C.stageMap k) ≫ D.map h.left := by
    rw [← Category.assoc, hv₁, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (C.stageMap_naturality h)
  have h₁ : pullback.lift v _ hv ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ g =
      pullback.fst _ _ ≫ m ≫ g := by
    rw [pullback.lift_fst_assoc, ← Category.assoc, hv₁, Category.assoc]
  have h₂ : pullback.lift v _ hv ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ g =
      pullback.snd _ _ ≫ m ≫ g := by
    rw [pullback.lift_fst_assoc, ← Category.assoc, hv₂, Category.assoc]
  exact h₁.symm.trans ((congrArg (pullback.lift v _ hv ≫ ·) hg).trans h₂)

omit [IsCofiltered I] in
/-- The projections of the kernel pair of the chart of a stage agree over the stage. -/
theorem snd_comp_stageMap (j : Over i) :
    pullback.snd (C.toPullback j) (C.toPullback j) ≫ C.stageMap j =
      pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j := by
  rw [← C.toPullback_snd, pullback.condition_assoc]

omit [IsCofiltered I] in
/-- Let `g` be a morphism on the chart of a stage that over the limit factors through the base
change of `Y`. Over the limit it equalizes the kernel pair of the morphism to the base change of
`Y`. -/
theorem fst_comp_fst_comp_eq {j : Over i} {g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z}
    {f : pullback r (limit.π D i) ⟶ Z}
    (hgf : ∀ {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : T ⟶ yoneda.obj (C.siteDiagram.obj j))
      (y : T ⟶ limit D) (h : x ≫ C.stageMap j = y ≫ limit.π D j.left),
      x ≫ g = pullback.lift (x ≫ C.baseMap j ≫ q) y (comp_baseMap_comp C x y h) ≫ f) :
    pullback.fst (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j)
        (limit.π D j.left) ≫ pullback.fst _ _ ≫ g =
      pullback.fst (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j)
        (limit.π D j.left) ≫ pullback.snd _ _ ≫ g := by
  have hb : pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.baseMap j ≫ q =
      pullback.snd (C.toPullback j) (C.toPullback j) ≫ C.baseMap j ≫ q := by
    rw [← C.toPullback_fst, pullback.condition_assoc]
  have h₁ := (Category.assoc _ _ _).trans (pullback.condition
    (f := pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j) (g := limit.π D j.left))
  have h₂ : (pullback.fst (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j)
      (limit.π D j.left) ≫ pullback.snd _ _) ≫ C.stageMap j =
        pullback.snd _ _ ≫ limit.π D j.left := by
    rw [Category.assoc, snd_comp_stageMap, pullback.condition]
  rw [← Category.assoc, ← Category.assoc, hgf _ _ h₁, hgf _ _ h₂]
  refine congrArg (· ≫ f) (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, pullback.lift_fst, Category.assoc, Category.assoc, hb]
  · rw [pullback.lift_snd, pullback.lift_snd]

include hD hAffine hconv in
/-- Let `g` be a morphism over `D i` on the chart of a stage that over the limit factors through
the base change of `Y`. On the chart of a later stage it equalizes the kernel pair of the morphism
to the base change of `Y`. -/
theorem exists_equalizes_kernelPair (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) {a : Z ⟶ D.obj i}
    (ha : IsLocallyOfFinitePresentation B S hS a) {j : Over i}
    (hR : IsQuasiCompactSpace B S hS (pullback (C.toPullback j) (C.toPullback j)))
    {g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z} (hg : g ≫ a = C.stageMap j ≫ D.map j.hom)
    {f : pullback r (limit.π D i) ⟶ Z}
    (hgf : ∀ {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : T ⟶ yoneda.obj (C.siteDiagram.obj j))
      (y : T ⟶ limit D) (h : x ≫ C.stageMap j = y ≫ limit.π D j.left),
      x ≫ g = pullback.lift (x ≫ C.baseMap j ≫ q) y (comp_baseMap_comp C x y h) ≫ f) :
    ∃ (k : Over i) (h : k ⟶ j),
      pullback.fst (C.toPullback k) (C.toPullback k) ≫ yoneda.map (C.siteDiagram.map h) ≫ g =
        pullback.snd (C.toPullback k) (C.toPullback k) ≫ yoneda.map (C.siteDiagram.map h) ≫ g := by
  have hU := isAlgebraicSpace_yoneda B S hS (C.siteDiagram.obj j)
  have hK : IsAlgebraicSpace B S hS (pullback (C.toPullback j) (C.toPullback j)) :=
    isAlgebraicSpace_pullback B S hS _ _ hU hU
      (isAlgebraicSpace_pullback B S hS r (D.map j.hom) hY (hD j.left) (hD i))
  obtain ⟨k, e, hk⟩ := exists_fst_comp_eq hD hAffine hconv hK hR hZ (hD i)
    (pullback.fst (C.toPullback j) (C.toPullback j) ≫ C.stageMap j) (D.map j.hom) a ha
    (pullback.fst _ _ ≫ g) (pullback.snd _ _ ≫ g) (by rw [Category.assoc, hg, Category.assoc])
    (by rw [Category.assoc, hg, ← snd_comp_stageMap, Category.assoc])
    (fst_comp_fst_comp_eq C hgf)
  let h : Over.mk (e ≫ j.hom) ⟶ j := Over.homMk e
  have hgk := equalizes_of_fst_comp_eq C h (g := g) hk
  exact ⟨_, h, hgk⟩

omit [IsCofiltered I] in
/-- The kernel pair of the chart of a stage over the base change of `Y` is quasi-compact. -/
theorem isQuasiCompactSpace_chart_kernelPair (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (j : Over i) : IsQuasiCompactSpace B S hS (pullback (C.toPullback j) (C.toPullback j)) := by
  have hU := isAlgebraicSpace_yoneda B S hS (C.siteDiagram.obj j)
  have hUqc := isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (C.isAffine_obj j)
  exact isQuasiCompactSpace_pullback B S hS _ _ hU
    (isAlgebraicSpace_pullback B S hS r (D.map j.hom) hY (hD j.left) (hD i)) hUqc hUqc
    (isAbsolutelyQuasiSeparated_pullback B S hS r (D.map j.hom) hY (hD j.left) (hD i) hYqs
      (hQs j.left))

omit [IsCofiltered I] in
/-- A morphism `G` on the base change of `Y` to a stage that is given by `g` on the chart is given
by `f` over the limit. -/
theorem toPullback_comp_eq (L : C.LimitBridge) {j k : Over i} (h : k ⟶ j)
    {g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z} {G : pullback r (D.map k.hom) ⟶ Z}
    (hG : C.toPullback k ≫ G = yoneda.map (C.siteDiagram.map h) ≫ g)
    {f : pullback r (limit.π D i) ⟶ Z}
    (hgf : ∀ {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : T ⟶ yoneda.obj (C.siteDiagram.obj j))
      (y : T ⟶ limit D) (h : x ≫ C.stageMap j = y ≫ limit.π D j.left),
      x ≫ g = pullback.lift (x ≫ C.baseMap j ≫ q) y (comp_baseMap_comp C x y h) ≫ f) :
    L.toPullback ≫ pullbackToStage r k.hom ≫ G = L.toPullback ≫ f := by
  have hk : L.toPullback ≫ pullbackToStage r k.hom =
      yoneda.map (L.cone.π.app k) ≫ C.toPullback k := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackToStage_fst, L.toPullback_fst, C.toPullback_fst,
        L.baseMap_comp_assoc]
    · simp only [Category.assoc, pullbackToStage_snd, L.toPullback_snd_assoc, C.toPullback_snd,
        L.toLimit_comp_limitπ]
  rw [reassoc_of% hk, hG, ← Category.assoc, ← yoneda.map_comp, L.cone.w h,
    hgf _ L.toLimit (L.toLimit_comp_limitπ j).symm]
  exact congrArg (· ≫ f) (pullback.hom_ext
    (by rw [pullback.lift_fst, L.toPullback_fst, L.baseMap_comp_assoc])
    (by rw [pullback.lift_snd, L.toPullback_snd]))

end Existence

include hD hAffine hconv in
/-- Let `Y ⟶ D i` be quasi-compact and quasi-separated and `a : Z ⟶ D i` locally of finite
presentation. A morphism over `D i` from the base change of `Y` to the limit to `Z` is defined on
the base change to a stage. -/
theorem exists_pullbackToStage_comp_eq
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hDlim : IsAlgebraicSpace B S hS (limit D)) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (r : Y ⟶ D.obj i) (a : Z ⟶ D.obj i)
    (ha : IsLocallyOfFinitePresentation B S hS a) (f : pullback r (limit.π D i) ⟶ Z)
    (hf : f ≫ a = pullback.fst _ _ ≫ r) :
    ∃ (j : I) (e : j ⟶ i) (g : pullback r (D.map e) ⟶ Z),
      g ≫ a = pullback.fst _ _ ≫ r ∧ pullbackToStage r e ≫ g = f := by
  obtain ⟨U, q, hs, he⟩ := exists_affine_etale_atlas B S hS hY hYqc
  obtain ⟨C, ⟨L⟩⟩ := AffineChartSystem.exists_limitBridge hAffine hconv U (q ≫ r)
  obtain ⟨j, g, hg, hgf⟩ := C.exists_hom L (hD i) hZ a ha
    (pullback.lift (pullback.snd (limit.π D i) (q ≫ r) ≫ q) (pullback.fst _ _)
      (by rw [Category.assoc]; exact pullback.condition.symm) ≫ f)
    (by rw [Category.assoc, hf, pullback.lift_fst_assoc, Category.assoc, pullback.condition])
  have hgf' {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} := comp_eq_lift_comp (T := T) C hgf
  obtain ⟨k, h, hk⟩ := exists_equalizes_kernelPair hD hAffine hconv C hY hZ ha
    (isQuasiCompactSpace_chart_kernelPair C hD hQs hY hYqs j) hg hgf'
  have hYk := isAlgebraicSpace_pullback B S hS r (D.map k.hom) hY (hD k.left) (hD i)
  have hks := MorphismProperty.of_isPullback (P := representableSurjective B S hS)
    (C.isPullback_toPullback k) hs
  have hke := MorphismProperty.of_isPullback (P := representableEtale B S hS)
    (C.isPullback_toPullback k) he
  obtain ⟨G, hG⟩ := exists_hom_of_equalizes_atlas B S hS hYk hZ.isSheaf _ hks hke _ hk
  refine ⟨k.left, k.hom, G, ?_, ?_⟩
  · apply hom_ext_of_surjective_etale_atlas B S hS hYk (hD i).isSheaf _ hks hke
    rw [← Category.assoc, hG, Category.assoc, hg, ← Category.assoc, C.stageMap_naturality,
      Category.assoc, ← D.map_comp, Over.w h, C.toPullback_fst_assoc]
    exact (C.isPullback k).w
  · apply hom_ext_of_surjective_etale_atlas B S hS
      (isAlgebraicSpace_pullback B S hS r (limit.π D i) hY hDlim (hD i)) hZ.isSheaf L.toPullback
      (MorphismProperty.of_isPullback L.isPullback_toPullback hs)
      (MorphismProperty.of_isPullback L.isPullback_toPullback he)
    exact toPullback_comp_eq C L h hG hgf'

end AlgebraicGeometry.Space
