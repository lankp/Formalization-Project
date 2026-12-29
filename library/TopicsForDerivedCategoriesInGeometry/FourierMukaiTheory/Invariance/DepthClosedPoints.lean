/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PerfectAtPoint
public import TopicsForDerivedCategoriesInGeometry.Duality.DepthAtClosedPoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Linear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PointTensorComparison
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.PerfectTest
public import TriangulatedCategories.Basic

/-!
# Depth at closed points is a Fourier–Mukai invariant

Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms from algebraic spaces to the
spectrum of a field, and `E` in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ a kernel whose
transform $\Phi_E$ is an equivalence on $D^b_{\operatorname{coh}}$.  A perfect complex supported at
a closed point `x` of `Y₁` is sent to a complex whose support meets the closed points of `Y₂` in
points of the same depth as `x`, and every closed point of `Y₂` is reached in this way.

## Main results

* `DCAG.Invariance.localRingDepth_eq_of_isEquivalenceOn`,
  `DCAG.Invariance.exists_isClosedPt_mem_supp_transformOver`,
  `DCAG.Invariance.exists_isClosedPt_forall_mem_supp_transformOver`,
  `DCAG.Invariance.setOf_localRingDepth_eq_of_isEquivalenceOn`: [Lan26k, Theorem 5.2].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Theorem 5.2.
* [GL26, Remark 2.7, Corollary 1.4]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07TZ, 0BA3, 0BA6, 0H1U.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Invariance

open DCAG.IntegralTransform

open DCAG.BaseChange DCAG.CategoricalPreliminaries DCAG.RelativelyPerfect
open DCAG.AlgebraicSpace

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- A functor that is fully faithful on a full subcategory is injective on the morphisms between its
objects. -/
theorem _root_.DCAG.CategoricalPreliminaries.FullyFaithfulOn.map_injective {C D : Type*}
    [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) {A A' : C} (hA : P A) (hA' : P A') :
    Function.Injective (F.map : (A ⟶ A') → _) := by
  obtain ⟨h, -, hf⟩ := CategoricalPreliminaries.fullyFaithfulOn_iff_exists.1 hF
  exact fun f g hfg ↦ congrArg (fun a ↦ a.hom) (hf.map_injective (X := ⟨A, hA⟩) (Y := ⟨A', hA'⟩)
    (a₁ := ObjectProperty.homMk f) (a₂ := ObjectProperty.homMk g) (Q.hom_ext hfg))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}
  (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
  (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E))

include hf₁ hf₂ hΦ

include hE in
/-- The kernel of an equivalence is relatively perfect over both factors ([GL26, Remark 2.7]), and
its transform preserves perfect complexes ([GL26, Corollary 1.4]). -/
theorem isRelPerfOver_and_perf_transformOver :
    IsRelPerfOverFst f₁ f₂ E ∧ IsRelPerfOverSnd f₁ f₂ E ∧
      ∀ P : D B S hS Y₁, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ E).obj P) := by
  have hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂
    (isProperHom_snd hf₁)
  have hE' := dminusCoh_of_dbCoh hW hE
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn f₁ f₂ hk' hY₁ hY₂ hf₁ hf₂
    E hE' (.inr (.inr (.inl hΦ)))
  exact ⟨h₁, h₂, (isRelativelyPerfect_iff_transformOver_preserves f₁ f₂ hk'
    hf₁ hf₂ E hE').2.1 h₂⟩

include hE in
/-- Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic spaces with `k`
a field, and let $E \in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ be such that $\Phi_E$ is an
equivalence on $D^b_{\operatorname{coh}}$.  Then $\Phi_E$ commutes with the tensor product by the
dualizing complexes: $\Phi_E(P \otimes^{\mathbf L} f_1^!\mathcal{O}) \cong
\Phi_E(P) \otimes^{\mathbf L} f_2^!\mathcal{O}$ for `P` perfect on `Y₁`. -/
theorem nonempty_transformOver_tensorObj_upperShriek_iso
    (c₁ : DCAG.Duality.Compactification f₁)
    (c₂ : DCAG.Duality.Compactification f₂) {P : D B S hS Y₁} (hP : Perf Y₁ P) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    Nonempty ((transformOver f₁ f₂ E).obj (tensorObj P
        ((DCAG.Duality.upperShriek c₁ hk'.1 hk'.2.1).obj
          (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) ≅
      tensorObj ((transformOver f₁ f₂ E).obj P)
        ((DCAG.Duality.upperShriek c₂ hk'.1 hk'.2.1).obj
          (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) := by
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hperf := (isRelPerfOver_and_perf_transformOver hf₁ hf₂ hE hΦ).2.2
  obtain ⟨h, hF⟩ := isEquivalenceOn_iff_exists.1 hΦ
  let F := (DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ E) fun A ↦ h A.obj A.property
  let _ := modulesLinearOver (X := Y₁) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₁
  let _ := modulesLinearOver (X := Y₂) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₂
  have : (transformOver f₁ f₂ E).Linear k :=
    linear_spanTransform k (P := AlgebraicSpace.fieldObject hS hk σ)
      (𝟙 _) _ _ f₁ f₂ pullback.condition E
  have : F.IsEquivalence := hF
  have hlin : F.Linear k :=
    { map_smul a r := (DbCoh Y₂).hom_ext ((transformOver f₁ f₂ E).map_smul r a.hom) }
  exact Duality.nonempty_obj_tensorObj_upperShriek_iso hf₁ hf₂ c₁ c₂ F hlin
    (fun A hA ↦ hperf _ hA) ⟨P, Perfectness.perf_le_dbCoh hY₁.1 _ hP⟩ hP

include hE in
/-- **Theorem 5.2** (`thm:depth_correspondence`), the depth at a closed point of the support.  Let
$f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic spaces with `k` a field
and `E` in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ a kernel whose transform $\Phi_E$ is an
equivalence on $D^b_{\operatorname{coh}}$.  Let `P` be a perfect complex with support `{x}` for a
closed point `x` of `Y₁`.  Then $\operatorname{depth}_x(Y_1) = \operatorname{depth}_y(Y_2)$ for
every closed point `y` in the support of $\Phi_E(P)$.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $k$-partners given by
$E\in D^b_{\operatorname{coh}}(Y_1\times_k  Y_2)$.  For any closed point $x\in|Y_1|$, pick
$P_x\in\operatorname{Perf}(Y_1)$ with $\operatorname{Supp}(P_x)=\{x\}$.  Then for every closed point
$y\in\operatorname{Supp}(\Phi_E(P_x))$, $\operatorname{depth}_x(Y_1)=\operatorname{depth}_y(Y_2)$.
Furthermore, for every closed point $x\in|Y_1|$, the support of $\Phi_E(P_x)$ contains a closed
point, every closed point of $Y_2$ lies in $\operatorname{Supp}(\Phi_E(P_x))$ for some closed point
$x\in|Y_1|$, and $\{\operatorname{depth}_x(Y_1):x\in |Y_1|\textrm{ closed}\}
=\{\operatorname{depth}_y(Y_2):y\in |Y_2|\textrm{ closed}\}$. -/
@[paper Lan26k "thm:depth_correspondence" "(depth at a point of the support)"]
theorem localRingDepth_eq_of_isEquivalenceOn {x : Pts Y₁} (hx : IsClosedPt x) {P : D B S hS Y₁}
    (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x}) {y : Pts Y₂}
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) (hyc : IsClosedPt y) :
    AlgebraicGeometry.Space.localRingDepth B S hS x = AlgebraicGeometry.Space.localRingDepth B S hS
      y := by
  have hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  have hE₁ := (isRelPerfOver_and_perf_transformOver hf₁ hf₂ hE hΦ).1
  obtain ⟨c₁⟩ := DCAG.Duality.nonempty_compactification
    f₁ hk'.1 hk'.2.1 hf₁.1 hf₁.2.1
  obtain ⟨c₂⟩ := DCAG.Duality.nonempty_compactification
    f₂ hk'.1 hk'.2.1 hf₂.1 hf₂.2.1
  have hPc := Perfectness.perf_le_dbCoh hY₁.1 _ hP
  obtain ⟨e⟩ := nonempty_transformOver_tensorObj_upperShriek_iso hf₁ hf₂ hE hΦ c₁ c₂ hP
  obtain ⟨δ₁, hδ₁, hω₁⟩ := Duality.exists_localRingDepth_eq_and_supAt_upperShriek_eq hf₁ c₁ hx
  obtain ⟨δ₂, hδ₂, hω₂⟩ := Duality.exists_localRingDepth_eq_and_supAt_upperShriek_eq hf₂ c₂ hyc
  have h₁ := (supAt_transformOver_tensor_upperShriek hf₁ hf₂ hE hE₁ c₁ hx hP hPx hy).2
  have h₂ := (supp_tensorObj_and_supAt_tensorObj hY₂.2.2
    (dminusCoh_of_dbCoh hY₂ (hΦ.prop_obj P hPc))
    (dminusCoh_of_dbCoh hY₂ (Duality.dbCoh_upperShriek_fieldSpace hf₂ c₂).2)).2.2 y
    ⟨hy, (Duality.supp_upperShriek_fieldSpace hf₂.1 hf₂.2.1 c₂).symm ▸ Set.mem_univ y⟩
  have h₃ := congrArg sSup (cohomologyDegrees_eq_of_iso e y)
  rw [← supAt_eq_sSup, ← supAt_eq_sSup] at h₃
  have h₄ := (h₁.symm.trans h₃).trans h₂
  rw [hω₁, hω₂, add_right_inj, neg_inj, Nat.cast_inj] at h₄
  rw [hδ₁, hδ₂, h₄]

/-- **Theorem 5.2** (`thm:depth_correspondence`), a closed point in the support.  In the situation
of `localRingDepth_eq_of_isEquivalenceOn`, where the source statement is quoted, the support of
$\Phi_E(P)$ contains a closed point of `Y₂`. -/
@[paper Lan26k "thm:depth_correspondence" "(a closed point in the support)"]
theorem exists_isClosedPt_mem_supp_transformOver {x : Pts Y₁} {P : D B S hS Y₁} (hP : Perf Y₁ P)
    (hPx : supp Y₁ P = {x}) :
    ∃ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P), IsClosedPt y := by
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  have hPc := Perfectness.perf_le_dbCoh hY₁.1 _ hP
  obtain ⟨h, hF⟩ := isEquivalenceOn_iff_exists.1 hΦ
  let F := (DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ E) fun A ↦ h A.obj A.property
  have : F.IsEquivalence := hF
  have hne : (supp Y₂ ((transformOver f₁ f₂ E).obj P)).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h₀ ↦ ?_
    have hP₁ : IsZero (F.obj ⟨P, hPc⟩) :=
      IsZero.of_full_of_faithful_of_isZero (DbCoh Y₂).ι _ (Openness.isZero_of_supp_eq_empty h₀)
    have key (G : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [G.IsEquivalence]
        (hG : IsZero (G.obj ⟨P, hPc⟩)) : IsZero P :=
      (DbCoh Y₁).ι.map_isZero (IsZero.of_full_of_faithful_of_isZero G ⟨P, hPc⟩ hG)
    have hP₀ : IsZero P := key F hP₁
    obtain ⟨i, hi⟩ := (mem_supp_iff_nonempty_cohomologyDegrees P x).1 (hPx ▸ Set.mem_singleton x)
    have : P.IsLE (i - 1) := (DerivedCategory.isLE_iff P _).2 fun j _ ↦
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y₁.1 Y₁.2) j).map_isZero hP₀
    have := le_of_mem_cohomologyDegrees (n := i - 1) hi
    lia
  obtain ⟨hd, -, hft⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₂
  have := jacobsonSpace_pts hd hft
  exact nonempty_inter_closedPoints hne
    (Openness.isClosed_supp_of_dbCoh hY₂ (h P hPc)).isLocallyClosed

include hE in
/-- **Theorem 5.2** (`thm:depth_correspondence`), every closed point is reached.  In the situation
of `localRingDepth_eq_of_isEquivalenceOn`, where the source statement is quoted, let `P x` be a
perfect complex with support `{x}` for every closed point `x` of `Y₁`.  Then every closed point of
`Y₂` lies in the support of $\Phi_E(P_x)$ for some closed point `x` of `Y₁`. -/
@[paper Lan26k "thm:depth_correspondence" "(every closed point is reached)"]
theorem exists_isClosedPt_forall_mem_supp_transformOver (P : Pts Y₁ → D B S hS Y₁)
    (hP : ∀ x, IsClosedPt x → Perf Y₁ (P x)) (hPx : ∀ x, IsClosedPt x → supp Y₁ (P x) = {x})
    {y : Pts Y₂} (hy : IsClosedPt y) :
    ∃ x, IsClosedPt x ∧ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (P x)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  obtain ⟨-, -, hperf⟩ := isRelPerfOver_and_perf_transformOver hf₁ hf₂ hE hΦ
  have hff := hΦ.fullyFaithfulOn
  obtain ⟨G, hGs, hG₀⟩ := exists_dbCohSupported_singleton_not_isZero hY₂ hy
  obtain ⟨hG, hGy⟩ := dbCohSupported_iff.1 hGs
  obtain ⟨h, hF⟩ := isEquivalenceOn_iff_exists.1 hΦ
  obtain ⟨Q, ⟨e₀⟩⟩ := hF.essSurj.mem_essImage ⟨G, hG⟩
  let e : (transformOver f₁ f₂ E).obj Q.obj ≅ G := (DbCoh Y₂).ι.mapIso e₀
  have hQ₀ : ¬ IsZero Q.obj := fun h₀ ↦
    hG₀ (((transformOver f₁ f₂ E).map_isZero h₀).of_iso e.symm)
  obtain ⟨x, hx, i, f, hf⟩ :=
    exists_isClosedPt_and_hom_shift_ne_zero hY₁ P hP hPx Q.property hQ₀
  refine ⟨x, hx, not_not.1 fun hyx ↦ hf ?_⟩
  have hPc := Perfectness.perf_le_dbCoh hY₁.1 _ (hP x hx)
  have hT := hperf _ (hP x hx)
  have hD := perf_dual hT
  have hsub : Subsingleton ((transformOver f₁ f₂ E).obj (P x) ⟶ G⟦i⟧) := by
    refine (homShiftEquivDualTensor hT G i).subsingleton_congr.2 ?_
    have hz : IsZero (tensorObj (dual ((transformOver f₁ f₂ E).obj (P x))) G) := by
      refine Openness.isZero_of_supp_eq_empty ?_
      rw [(supp_tensorObj_and_supAt_tensorObj hY₂.2.2
        (dminusCoh_of_dbCoh hY₂ (Perfectness.perf_le_dbCoh hY₂.1 _ hD))
        (dminusCoh_of_dbCoh hY₂ hG)).2.1, supp_dual hY₂ hT, ← Set.disjoint_iff_inter_eq_empty]
      exact (Set.disjoint_singleton_right.2 hyx).mono_right hGy
    exact ⟨fun a b ↦ ((shiftFunctor (D B S hS Y₂) i).map_isZero hz).eq_of_tgt a b⟩
  obtain ⟨e'⟩ : Nonempty ((transformOver f₁ f₂ E).obj (Q.obj⟦i⟧) ≅ G⟦i⟧) :=
    ⟨((transformOver f₁ f₂ E).commShiftIso i).app Q.obj ≪≫
      (shiftFunctor (D B S hS Y₂) i).mapIso e⟩
  exact hff.map_injective hPc ((DbCoh Y₁).le_shift i _ Q.property)
    ((e'.cancel_iso_hom_right _ _).1 (Subsingleton.elim _ _))

include hE in
/-- **Theorem 5.2** (`thm:depth_correspondence`), the sets of depths.  In the situation of
`localRingDepth_eq_of_isEquivalenceOn`, where the source statement is quoted, the depths of `Y₁` at
its closed points and the depths of `Y₂` at its closed points form the same set. -/
@[paper Lan26k "thm:depth_correspondence" "(the sets of depths)"]
theorem setOf_localRingDepth_eq_of_isEquivalenceOn :
    {d | ∃ x : Pts Y₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
      {d | ∃ y : Pts Y₂, IsClosedPt y ∧ AlgebraicGeometry.Space.localRingDepth B S hS y = d} := by
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hex (x : Pts Y₁) : ∃ P : D B S hS Y₁, IsClosedPt x → Perf Y₁ P ∧ supp Y₁ P = {x} := by
    by_cases hx : IsClosedPt x
    · obtain ⟨P, hP⟩ := exists_perf_supp_eq_singleton hY₁ hx
      exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨IntegralTransform.structureObj Y₁, fun h ↦ (hx h).elim⟩
  choose P hP using hex
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyc⟩ :=
      exists_isClosedPt_mem_supp_transformOver hf₁ hf₂ hΦ (hP x hx).1 (hP x hx).2
    exact ⟨y, hyc, (localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ hx (hP x hx).1 (hP x hx).2
      hy hyc).symm⟩
  · rintro ⟨y, hyc, rfl⟩
    obtain ⟨x, hx, hy⟩ := exists_isClosedPt_forall_mem_supp_transformOver hf₁ hf₂ hE hΦ P
      (fun x hx ↦ (hP x hx).1) (fun x hx ↦ (hP x hx).2) hyc
    exact ⟨x, hx, localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ hx (hP x hx).1 (hP x hx).2
      hy hyc⟩

end DCAG.Invariance
