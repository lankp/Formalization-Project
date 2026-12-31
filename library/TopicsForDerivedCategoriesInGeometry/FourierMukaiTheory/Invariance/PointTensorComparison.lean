/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FlatOverFieldTarget
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleChartsAtPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.FiniteSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.LocalRingSpectrum
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSupTensor
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Preservation
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.Duality.DualizingSupport
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectSerreDuality
public import TopicsForDerivedCategoriesInGeometry.Duality.RightAdjoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# The pointwise supremum of the transform of a complex supported at a closed point

Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field `k`, let
$E \in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ be relatively perfect over $Y_1$ and `P` a
perfect complex on $Y_1$ whose support is a closed point `x`.  At a point `y` in the support of
$\Phi_E(P)$, the supremum of $\Phi_E(P \otimes^{\mathbf L} M)$ is the sum of the supremum of
$\Phi_E(P)$ at `y` and of the supremum of `M` at `x`.

## Main results

* `DCAG.Invariance.supAt_transformOver_tensorObj`: the statement for any
  $M \in D^b_{\operatorname{coh}}(Y_1)$ with `x` in its support.
* `DCAG.Invariance.supAt_transformOver_tensor_upperShriek`: Lemma 5.1, the case
  $M = f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 5.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H4, 07A4, 08IR.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.Invariance

open DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The spectrum of the local ring of a point of a scheme étale over a Noetherian algebraic space is
Noetherian. -/
theorem isNoetherianSpace_specStalk {Y : AlgebraicSpaces B S hS}
    (hY : IsNoetherianSpace Y) {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ Y}
    (ha : Space.IsEtale B S hS a.hom) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsNoetherianSpace (yonedaSpace B S hS (BigFppfOver.specStalk B S hS U u)) := by
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) Y.2).1
      hY.2.2 U a.hom ((isEtale_iff_presheaf_of_yoneda B S hS _).1 ha)
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (BigFppfOver.specStalk B S hS U u)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec _))
  exact AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian _

/-- Let `q : V ⟶ T` be a proper morphism to a Noetherian algebraic space and `p : W ⟶ V` a closed
immersion with `p ≫ q` finite.  An object of `D^b_coh(V)` with support in the image of `W` is zero
if and only if its derived direct image `Rq_*C` is ([Lan26k, Lemma 4.3]). -/
theorem isZero_push_obj_iff_of_isFinite
    {V T W : AlgebraicSpaces B S hS} (q : V ⟶ T) (p : W ⟶ V) (hT : IsNoetherianSpace T)
    (hq : IsProperHom q) (hp : IsClosedImmersion B S hS p.hom)
    (hqp : IsFinite B S hS (p ≫ q).hom) {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) : IsZero ((push q).obj C) ↔ IsZero C := by
  refine ⟨fun h ↦ not_not.1 fun h₀ ↦ ?_, isZero_push_obj q⟩
  obtain ⟨j, hj⟩ := DerivedCategory.exists_not_isZero_homology h₀
  obtain ⟨e⟩ := nonempty_homology_push_iso_of_isFinite q p hT hq hp hqp hC j
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  have h' : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS T.1 T.2) j).obj
    ((push q).obj C)) := Functor.map_isZero _ h
  exact hj ((isZero_modulePushforward_obj_iff_of_isFinite q p hT hq hp hqp
    (((dbCoh_iff_of_isNoetherian hV C).1 (dbCohSupported_iff.1 hC).1).2 j)
    ((supportOfSheaf_homology_subset_supp V C j).trans (dbCohSupported_iff.1 hC).2)).1
      (h'.of_iso e.symm))

/-- Let `p : V ⟶ Y` be a flat morphism from a locally Noetherian algebraic space, `C` a nonzero
object of $D^-_{\operatorname{coh}}(V)$ whose support lies over the point `x` of `Y`, and `M` an
object of $D^-_{\operatorname{coh}}(Y)$ with `x` in its support.  Then
$C \otimes^{\mathbf L} \mathbf{L}p^*M$ has the support of `C`, and its supremum is
$\operatorname{sup}(C) + \operatorname{sup}_x(M)$. -/
theorem supp_and_sup_tensorObj_pull {V Y : AlgebraicSpaces B S hS} {p : V ⟶ Y} (hp : IsFlatHom p)
    (hV : HasEtaleLocalProperty B S hS V.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {C : D B S hS V} (hC : DminusCoh V C) (hC₀ : ¬ IsZero C) {x : Pts Y}
    (hCx : supp V C ⊆ ptsMap p ⁻¹' {x}) {M : D B S hS Y} (hM : Dqc Y M)
    (hpM : DminusCoh V ((pull p).obj M)) (hx : x ∈ supp Y M) :
    supp V (tensorObj C ((pull p).obj M)) = supp V C ∧
      ¬ IsZero (tensorObj C ((pull p).obj M)) ∧
      (tensorObj C ((pull p).obj M)).sup = C.sup + supAt M x := by
  have hminus {E : D B S hS V} (hE : DminusCoh V E) : DerivedCategory.TStructure.t.minus E := by
    obtain ⟨n, hn⟩ := hE.1
    exact ⟨n, (DerivedCategory.isLE_iff E n).2 hn⟩
  have hw (w) (h : w ∈ supp V C) := supAt_pull_of_isFlat hp hM (hCx h)
  obtain ⟨hT, hs, hsup⟩ := supp_tensorObj_and_supAt_tensorObj hV hC hpM
  have hs' : supp V (tensorObj C ((pull p).obj M)) = supp V C :=
    hs.trans (Set.inter_eq_left.2 fun w h ↦ (hw w h).1.2 hx)
  obtain ⟨⟨w, h, hwC⟩, hle⟩ := isGreatest_sup hC₀ (hminus hC)
  have h₀ : ¬ IsZero (tensorObj C ((pull p).obj M)) := fun h' ↦ by
    obtain ⟨i, hi⟩ := (mem_supp_iff_nonempty_cohomologyDegrees _ w).1 (hs'.symm ▸ h)
    have h'' : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) i).obj
      (tensorObj C ((pull p).obj M))) := Functor.map_isZero _ h'
    exact (Set.ext_iff.1 ((supportOfSheaf_eq_empty_iff_isZero B S hS V _).2 h'') w).1
      (mem_cohomologyDegrees_iff_mem_supportOfSheaf.1 hi)
  have key (v) (h : v ∈ supp V C) :
      supAt (tensorObj C ((pull p).obj M)) v = supAt C v + supAt M x := by
    rw [hsup v ⟨h, (hw v h).1.2 hx⟩, (hw v h).2]
  refine ⟨hs', h₀, (isGreatest_sup h₀ (hminus hT)).unique ⟨⟨w, hs' ▸ h, ?_⟩, ?_⟩⟩
  · rw [key w h, hwC]
  · rintro _ ⟨v, h', rfl⟩
    rw [key v (hs' ▸ h')]
    exact add_le_add_left (hle ⟨v, hs' ▸ h', rfl⟩) _

/-- **The transform on a flat test space.**  Let `Y₁ ⟵ W ⟶ Y₂` be a span with projections `p₁`,
`p₂`, `h : T ⟶ Y₂` a flat morphism and `V = W ×_{Y₂} T` with projections `g` and `q`.  Then
$\mathbf{L}h^*\Phi_E(A) \cong
\mathbf{R}q_*(\mathbf{L}(p_1 g)^*A \otimes^{\mathbf L} \mathbf{L}g^*E)$
for `A` and `E` with quasi-coherent cohomology. -/
theorem nonempty_pull_spanTransform_iso {W V T Y₁ Y₂ : AlgebraicSpaces B S hS} {p₁ : W ⟶ Y₁}
    {p₂ : W ⟶ Y₂} {h : T ⟶ Y₂} {g : V ⟶ W} {q : V ⟶ T} (sq : IsPullback g q p₂ h)
    (hc : IsQuasiCompact B S hS p₂.hom) (hs : IsQuasiSeparated B S hS p₂.hom) (hh : IsFlatHom h)
    {E : D B S hS W} (hE : Dqc W E) {A : D B S hS Y₁} (hA : Dqc Y₁ A) :
    Nonempty ((pull h).obj ((spanTransform p₁ p₂ E).obj A) ≅
      (push q).obj (tensorObj ((pull (g ≫ p₁)).obj A) ((pull g).obj E))) := by
  let F := tensorObj ((pull p₁).obj A) E
  let e : (pull h).obj ((push p₂).obj F) ≅ (push q).obj ((pull g).obj F) :=
    @asIso _ _ _ _ (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app F)
      (Mates.isIso_theta_app_of_isFlat sq hc hs hh F (qcohDerived_smallEtaleDerivedTensor W _ _
        (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p₁ A hA) hE))
  rw [spanTransform_obj]
  exact ⟨e ≪≫ (push q).mapIso ((smallEtaleDerivedPullbackTensorIso g).app ((pull p₁).obj A, E) ≪≫
    ((tensor V).mapIso ((BaseChange.pullComp B S hS g p₁).symm.app A)).app _)⟩

/-- $\mathbf{L}p^*(P \otimes^{\mathbf L} M) \otimes^{\mathbf L} F \cong
(\mathbf{L}p^*P \otimes^{\mathbf L} F) \otimes^{\mathbf L} \mathbf{L}p^*M$ (Stacks 07A4, with the
associativity and the symmetry of the derived tensor product). -/
def pullTensorSwapIso {V Y : AlgebraicSpaces B S hS} (p : V ⟶ Y) (P M : D B S hS Y)
    (F : D B S hS V) : tensorObj ((pull p).obj (tensorObj P M)) F ≅
      tensorObj (tensorObj ((pull p).obj P) F) ((pull p).obj M) :=
  ((tensor V).mapIso ((smallEtaleDerivedPullbackTensorIso p).app (P, M))).app F ≪≫
    (tensorAssoc _ _).app _ ≪≫
    ((tensor V).obj ((pull p).obj P)).mapIso (((tensorBraiding V).app ((pull p).obj M)).app F) ≪≫
    ((tensorAssoc _ _).app _).symm

/-- **The transform and flat pullback on a finite support.**  Let `q : V ⟶ T` be a proper morphism
to a Noetherian algebraic space, `j : W ⟶ V` a closed immersion with `j ≫ q` finite, `p : V ⟶ Y` a
flat morphism and `x` a point of `Y` with $|p|^{-1}(x) \subseteq |j|(|W|)$.  Let `C` be a nonzero
object of $D^b_{\operatorname{coh}}(V)$ with support over `x`, and `M` an object of
$D^b_{\operatorname{coh}}(Y)$ with `x` in its support, such that
$C \otimes^{\mathbf L} \mathbf{L}p^*M$ is in $D^b_{\operatorname{coh}}(V)$.  Then
$\mathbf{R}q_*(C \otimes^{\mathbf L} \mathbf{L}p^*M)$ is nonzero, with supremum
$\operatorname{sup}(\mathbf{R}q_*C) + \operatorname{sup}_x(M)$. -/
theorem not_isZero_and_sup_push_tensorObj_pull
    {V T W Y : AlgebraicSpaces B S hS} {q : V ⟶ T} {j : W ⟶ V} {p : V ⟶ Y}
    (hT : IsNoetherianSpace T) (hq : IsProperHom q) (hj : IsClosedImmersion B S hS j.hom)
    (hjq : IsFinite B S hS (j ≫ q).hom) (hp : IsFlatHom p) {x : Pts Y}
    (hjx : ptsMap p ⁻¹' {x} ⊆ Set.range (ptsMap j)) {C : D B S hS V} (hC : DbCoh V C)
    (hC₀ : ¬ IsZero C) (hCx : supp V C ⊆ ptsMap p ⁻¹' {x}) {M : D B S hS Y} (hM : DbCoh Y M)
    (hC' : DbCoh V (tensorObj C ((pull p).obj M))) (hx : x ∈ supp Y M) :
    ¬ IsZero ((push q).obj (tensorObj C ((pull p).obj M))) ∧
      ((push q).obj (tensorObj C ((pull p).obj M))).sup =
        ((push q).obj C).sup + supAt M x := by
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  obtain ⟨hs, h₀, hsup⟩ := supp_and_sup_tensorObj_pull hp hV.2.2 (dminusCoh_of_dbCoh hV hC) hC₀
    hCx hM.dqc (dminusCoh_of_dbCoh hV (dbCoh_pull hp hM)) hx
  have hCs' : DbCohSupported V (Set.range (ptsMap j)) (tensorObj C ((pull p).obj M)) :=
    dbCohSupported_iff.2 ⟨hC', (hs.trans_subset hCx).trans hjx⟩
  refine ⟨fun h ↦ h₀ ((isZero_push_obj_iff_of_isFinite q j hT hq hj hjq hCs').1 h), ?_⟩
  rw [sup_push_of_isFinite q j hT hq hj hjq hCs',
    sup_push_of_isFinite q j hT hq hj hjq (dbCohSupported_iff.2 ⟨hC, hCx.trans hjx⟩), hsup]

/-- The case of a tensor product $\mathbf{L}p^*P \otimes^{\mathbf L} F$ of
`not_isZero_and_sup_push_tensorObj_pull`: let `P` be an object of $D^b_{\operatorname{coh}}(Y)$ with
support `{x}` and `F` an object of $D^b_{\operatorname{coh}}(V)$ such that
$\mathbf{R}q_*(\mathbf{L}p^*P \otimes^{\mathbf L} F)$ is nonzero.  Then
$\mathbf{R}q_*(\mathbf{L}p^*(P \otimes^{\mathbf L} M) \otimes^{\mathbf L} F)$ is nonzero, and its
supremum is larger by $\operatorname{sup}_x(M)$. -/
theorem not_isZero_and_sup_push_tensorObj_pull_tensorObj
    {V T W Y : AlgebraicSpaces B S hS} {q : V ⟶ T} {j : W ⟶ V} {p : V ⟶ Y}
    (hT : IsNoetherianSpace T) (hq : IsProperHom q) (hj : IsClosedImmersion B S hS j.hom)
    (hjq : IsFinite B S hS (j ≫ q).hom) (hp : IsFlatHom p) {x : Pts Y}
    (hjx : ptsMap p ⁻¹' {x} ⊆ Set.range (ptsMap j)) {P : D B S hS Y} (hP : DbCoh Y P)
    (hPx : supp Y P = {x}) {F : D B S hS V} (hF : DbCoh V F)
    (hC : DbCoh V (tensorObj ((pull p).obj P) F))
    (hC₀ : ¬ IsZero ((push q).obj (tensorObj ((pull p).obj P) F))) {M : D B S hS Y}
    (hM : DbCoh Y M) (hC' : DbCoh V (tensorObj ((pull p).obj (tensorObj P M)) F))
    (hx : x ∈ supp Y M) :
    ¬ IsZero ((push q).obj (tensorObj ((pull p).obj (tensorObj P M)) F)) ∧
      ((push q).obj (tensorObj ((pull p).obj (tensorObj P M)) F)).sup =
        ((push q).obj (tensorObj ((pull p).obj P) F)).sup + supAt M x := by
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  have hCx : supp V (tensorObj ((pull p).obj P) F) ⊆ ptsMap p ⁻¹' {x} := fun v hv ↦ by
    have hv' := (supp_tensorObj_and_supAt_tensorObj hV.2.2
      (dminusCoh_of_dbCoh hV (dbCoh_pull hp hP)) (dminusCoh_of_dbCoh hV hF)).2.1 ▸ hv
    exact hPx ▸ (supAt_pull_of_isFlat hp hP.dqc rfl).1.1 hv'.1
  let e := pullTensorSwapIso p P M F
  obtain ⟨h₀, hsup⟩ := not_isZero_and_sup_push_tensorObj_pull hT hq hj hjq hp hjx hC
    (fun h ↦ hC₀ (isZero_push_obj q h)) hCx hM ((DbCoh _).prop_of_iso e hC') hx
  exact ⟨fun h ↦ h₀ (h.of_iso ((push q).mapIso e).symm),
    (DerivedCategory.sup_eq_of_iso ((push q).mapIso e)).trans hsup⟩

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- Let `Y₁` be proper over the spectrum of a field, `x` a closed point of `Y₁` and `V` the base
change of `Y₁` along a morphism `t : T ⟶ Spec k`, with projections `p` and `q`.  Then a closed
subspace of `V` which is finite over `T` contains the points of `V` over `x`: the base change of the
residual space of `x`. -/
theorem exists_isClosedImmersion_isFinite_comp_of_isPullback (hf₁ : IsProperHom f₁)
    {V T : AlgebraicSpaces B S hS} {p : V ⟶ Y₁} {q : V ⟶ T}
    {t : T ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (sq : IsPullback p q f₁ t) {x : Pts Y₁} (hx : IsClosedPt x) :
    ∃ (W : AlgebraicSpaces B S hS) (j : W ⟶ V), IsClosedImmersion B S hS j.hom ∧
      IsFinite B S hS (j ≫ q).hom ∧ ptsMap p ⁻¹' {x} ⊆ Set.range (ptsMap j) := by
  obtain ⟨hd, -, hft⟩ :=
    isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₁
  have hN := (isNoetherianSpace_of_isProperHom f₁
    isNoetherianSpace_fieldSpace hf₁).2.2
  obtain ⟨Z, i, hi, hix, hif⟩ := exists_isClosedImmersion_isFinite_comp hd hN hft hx
  have sqj : IsPullback (pullback.fst p i) (pullback.snd p i) p i := IsPullback.of_hasPullback _ _
  refine ⟨_, pullback.fst p i, (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (sqj.map (ObjectProperty.ι _)).flip hi,
    isFinite_of_isPullback B S hS (f := (i ≫ f₁).hom) (g := t.hom) (k := (pullback.snd p i).hom)
      ((sqj.flip.paste_vert sq).map (ObjectProperty.ι _)) hif, fun v hv ↦ ?_⟩
  obtain ⟨z, hz⟩ : ptsMap p v ∈ Set.range (ptsMap i) := hix ▸ hv
  obtain ⟨w, hw, -⟩ :=
    exists_points_of_isPullback B S hS (sqj.map (ObjectProperty.ι _)) v z hz.symm
  exact ⟨w, hw⟩

section Transform

variable (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
  (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E) {V : AlgebraicSpaces B S hS}
  {g : V ⟶ pullback f₁ f₂} (hg : IsFlatHom g)

include hf₁ hf₂ hE hE₁

omit hf₁ hf₂ in
include hg in
/-- Let `E` in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ be relatively perfect over `Y₁`, `g` a
flat morphism to $Y_1 \times_k Y_2$ and `p = p₁ ∘ g`.  Then
$\mathbf{L}p^*A \otimes^{\mathbf L} \mathbf{L}g^*E$ is in $D^b_{\operatorname{coh}}(V)$ for `A` in
$D^b_{\operatorname{coh}}(Y_1)$. -/
theorem dbCoh_tensorObj_pull_comp_pull {A : D B S hS Y₁} (hA : DbCoh Y₁ A) :
    DbCoh V (tensorObj ((pull (g ≫ pullback.fst f₁ f₂)).obj A) ((pull g).obj E)) :=
  (DbCoh V).prop_of_iso ((smallEtaleDerivedPullbackTensorIso g).app
      ((pull (pullback.fst f₁ f₂)).obj A, E) ≪≫
    ((tensor V).mapIso ((BaseChange.pullComp B S hS g (pullback.fst f₁ f₂)).symm.app A)).app _)
    (dbCoh_pull hg
      (dbCoh_tensorObj_pull f₁ f₂ hE.isPseudoCoherent hE₁ hA))

/-- The support and the pointwise supremum of a transform, on the spectrum of a local ring.  Let
`(U, u)` be an étale germ of `Y₂` at `y`, `h` the morphism
$\operatorname{Spec}(\mathcal{O}_{U,u}) \to Y_2$ and
$V = (Y_1 \times_k Y_2) \times_{Y_2} \operatorname{Spec}(\mathcal{O}_{U,u})$ with projections `g`
and `q`.  Then `y` is in the support of $\Phi_E(A)$ if and only if
$K = \mathbf{R}q_*(\mathbf{L}(p_1 g)^*A \otimes^{\mathbf L} \mathbf{L}g^*E)$ is not zero, and
$\operatorname{sup}_y(\Phi_E(A)) = \operatorname{sup}(K)$. -/
theorem mem_supp_transformOver_iff_and_supAt_transformOver_eq {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ Y₂} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} {y : Pts Y₂} (hu : ChartPoint B S hS U a.hom u y)
    {q : V ⟶ yonedaSpace B S hS (BigFppfOver.specStalk B S hS U u)}
    (sq : IsPullback g q (pullback.snd f₁ f₂) (fromSpecStalkHom a u)) {A : D B S hS Y₁}
    (hA : DbCoh Y₁ A) :
    (y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj A) ↔ ¬ IsZero ((push q).obj
      (tensorObj ((pull (g ≫ pullback.fst f₁ f₂)).obj A) ((pull g).obj E)))) ∧
    supAt ((transformOver f₁ f₂ E).obj A) y = ((push q).obj
      (tensorObj ((pull (g ≫ pullback.fst f₁ f₂)).obj A) ((pull g).obj E))).sup := by
  have hp₂ : IsProperHom (pullback.snd f₁ f₂) := isProperHom_snd hf₁
  obtain ⟨e⟩ := nonempty_pull_spanTransform_iso (p₁ := pullback.fst f₁ f₂) sq hp₂.2.1.2
    (IntegralTransform.isQuasiSeparated_of_isProper hp₂) (isFlatHom_fromSpecStalkHom ha) hE.dqc
      hA.dqc
  obtain ⟨h₁, h₂⟩ := mem_supp_iff_and_supAt_eq_sup_pull_fromSpecStalkHom ha hu
    (transformOver_preserves_dbCoh_of_isRelativelyPerfect f₁ f₂
      isNoetherianSpace_fieldSpace hf₁ hf₂ hE.dqc hE.isPseudoCoherent hE₁ A
        hA).dqc
  exact ⟨h₁.trans (not_congr e.isZero_iff), h₂.trans (DerivedCategory.sup_eq_of_iso e)⟩

/-- [Lan26k, Lemma 5.1], for any object `M` of $D^b_{\operatorname{coh}}(Y_1)$ with `x` in its
support in place of $f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$. -/
theorem supAt_transformOver_tensorObj {x : Pts Y₁} (hx : IsClosedPt x) {y : Pts Y₂}
    {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x})
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) {M : D B S hS Y₁} (hM : DbCoh Y₁ M)
    (hxM : x ∈ supp Y₁ M) :
    y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (tensorObj P M)) ∧
      supAt ((transformOver f₁ f₂ E).obj (tensorObj P M)) y =
        supAt ((transformOver f₁ f₂ E).obj P) y + supAt M x := by
  have hk' : IsNoetherianSpace (AlgebraicSpace.fieldSpace hS hk σ) :=
    isNoetherianSpace_fieldSpace
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hk' hf₁
  obtain ⟨U, a, u, -, ha, hu⟩ := exists_isAffine_isEtale_chartPoint y
  let h := fromSpecStalkHom a u
  have hT := isNoetherianSpace_specStalk (isNoetherianSpace_of_isProperHom f₂ hk' hf₂) ha u
  let g := pullback.fst (pullback.snd f₁ f₂) h
  let q := pullback.snd (pullback.snd f₁ f₂) h
  let p := g ≫ pullback.fst f₁ f₂
  have sq : IsPullback g q (pullback.snd f₁ f₂) h := IsPullback.of_hasPullback _ _
  have sq₁ : IsPullback p q f₁ (h ≫ f₂) :=
    (sq.flip.paste_vert (IsPullback.of_hasPullback f₁ f₂).flip).flip
  have hq : IsProperHom q := isProperHom_snd (isProperHom_snd hf₁)
  have hg : IsFlatHom g := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip
    (isFlatHom_fromSpecStalkHom ha)
  have hp : IsFlatHom p := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq₁.flip
    (isFlat_to_field B S hS (yonedaSpace B S hS _).2 (Iso.refl _) (h ≫ f₂).hom)
  obtain ⟨W, j, hj, hjq, hjx⟩ := exists_isClosedImmersion_isFinite_comp_of_isPullback hf₁ sq₁ hx
  have hPc := Perfectness.perf_le_dbCoh hY₁.1 P hP
  have hPM := dbCoh_tensorObj_of_perf hY₁.1 hP hM
  have key {A : D B S hS Y₁} (hA : DbCoh Y₁ A) :=
    mem_supp_transformOver_iff_and_supAt_transformOver_eq hf₁ hf₂ hE hE₁ ha hu sq hA
  obtain ⟨h₀, hsup⟩ := not_isZero_and_sup_push_tensorObj_pull_tensorObj hT hq hj hjq hp hjx hPc
    hPx (dbCoh_pull hg hE) (dbCoh_tensorObj_pull_comp_pull hE hE₁ hg hPc) ((key hPc).1.1 hy) hM
    (dbCoh_tensorObj_pull_comp_pull hE hE₁ hg hPM) hxM
  exact ⟨(key hPM).1.2 h₀,
    (key hPM).2.trans (hsup.trans (congrArg (· + supAt M x) (key hPc).2.symm))⟩

/-- **Lemma 5.1** (`lem:point_tensor_comparison`).  Let $f_i \colon Y_i \to \operatorname{Spec}(k)$
be proper morphisms of algebraic spaces with `k` a field,
$E \in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ relatively perfect over $Y_1$, `x` a closed point
of $Y_1$ and $P_x$ a perfect complex with $\operatorname{Supp}(P_x) = \{x\}$.  If `y` is in the
support of $\Phi_E(P_x)$, it is in the support of
$\Phi_E(P_x \otimes^{\mathbf L} f_1^!\mathcal{O}_{\operatorname{Spec}(k)})$, and
$$\operatorname{sup}_y(\Phi_E(P_x \otimes^{\mathbf L} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))
= \operatorname{sup}_y(\Phi_E(P_x)) +
\operatorname{sup}_x(f_1^!\mathcal{O}_{\operatorname{Spec}(k)}).$$

Source statement: Consider proper morphisms of algebraic spaces
$f_i \colon Y_i \to \operatorname{Spec}(k)$ where $k$ is a field. Let $x\in|Y_1|$ be a closed point,
$y\in|Y_2|$, and $E\in D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$ be relatively perfect over $Y_1$.
Choose $P_x\in\operatorname{Perf}(Y_1)$ such that $\operatorname{Supp}(P_x)=\{x\}$. Assume
$y\in\operatorname{Supp}(\Phi_E(P_x))$. Then
$y\in\operatorname{Supp}(\Phi_E(P_x\otimes^{\mathbf{L}}
f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))$, and
$\operatorname{sup}_y(\Phi_E(P_x\otimes^{\mathbf{L}} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))
=\operatorname{sup}_y(\Phi_E(P_x))
+\operatorname{sup}_x(f_1^!\mathcal{O}_{\operatorname{Spec}(k)})$.
-/
@[paper Lan26k "lem:point_tensor_comparison"]
theorem supAt_transformOver_tensor_upperShriek (c : Duality.Compactification f₁) {x : Pts Y₁}
    (hx : IsClosedPt x) {y : Pts Y₂} {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x})
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    let ω := ((Duality.upperShriek c hk'.1 hk'.2.1).obj
      (IntegralTransform.structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (tensorObj P ω)) ∧
      supAt ((transformOver f₁ f₂ E).obj (tensorObj P ω)) y =
        supAt ((transformOver f₁ f₂ E).obj P) y + supAt ω x := by
  intro hk' ω
  exact supAt_transformOver_tensorObj hf₁ hf₂ hE hE₁ hx hP hPx hy
    (Duality.dbCoh_upperShriek_fieldSpace hf₁ c).2
    ((Duality.supp_upperShriek_fieldSpace hf₁.1 hf₁.2.1 c).symm ▸ Set.mem_univ x)

/-- **The pointwise supremum of the transform of $P \otimes^{\mathbf L} \omega$** ([Lan26k,
Lemma 5.1]), for $\omega = R(\mathcal{O}_{\operatorname{Spec}(k)})$ and any right adjoint `R` of
$\mathbf{R}(f_1)_*$ on $D_{qc}$. -/
theorem supAt_transformOver_tensor_of_adjunction {hqc : IsQuasiCompact B S hS f₁.hom}
    {hqs : IsQuasiSeparated B S hS f₁.hom}
    {R : (Dqc (AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (adj : pushQc f₁ hqc hqs ⊣ R) {x : Pts Y₁} (hx : IsClosedPt x) {y : Pts Y₂} {P : D B S hS Y₁}
    (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x})
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) :
    let ω := (R.obj (IntegralTransform.structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (tensorObj P ω)) ∧
      supAt ((transformOver f₁ f₂ E).obj (tensorObj P ω)) y =
        supAt ((transformOver f₁ f₂ E).obj P) y + supAt ω x := by
  intro ω
  exact supAt_transformOver_tensorObj hf₁ hf₂ hE hE₁ hx hP hPx hy
    (Duality.dbCoh_of_adjunction hf₁ adj)
    ((Duality.supp_eq_univ_of_adjunction hf₁ adj).symm ▸ Set.mem_univ x)

end Transform

end DCAG.Invariance
