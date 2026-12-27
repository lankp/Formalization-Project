/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.AlgebraicSpace.Coherent.Permanence
import FourierMukai.DirectImageLocalization.Basic
import FourierMukai.DirectImageLocalization.ProperDirectImage
import FourierMukai.DirectImageLocalization.StructureUnit
import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift
import FourierMukai.Invariance.BoundedBelow
import FourierMukai.Perfectness.Affine

/-!
# Full faithfulness and the morphisms killed by the direct image

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and
`T ⊆ |X|` a closed subset.  The functor `Φ^T_f` on the quotient of `D^b_{coh,|f|⁻¹(T)}(Y)` by the
kernel of `Rf_*` is fully faithful if and only if every morphism of `D^b_{coh,|f|⁻¹(T)}(Y)` that is
killed by `Rf_*` factors through an object that is killed by `Rf_*`.  In any case such a morphism is
the composite of two morphisms that are killed by `Rf_*`.

The objects `Lf^*M` need not be bounded.  They are replaced by their truncations `τ^{≥ c-r}`, where
`r` bounds the cohomological dimension of `Rf_*`: the direct image of the cone of
`L ⟶ τ^{≥ c-r}L` has no cohomology in degrees above `c - 2`.

## Main results

* `FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_iff`: the criterion.
* `FourierMukai.DirectImageLocalization.exists_comp_eq_of_push_map_eq_zero_of_dbCohSupported`: the
  factorization into two morphisms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 4.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 06XS.

## Tags

derived direct image, Verdier quotient, fully faithful, truncation
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

section Triangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `N ⟶ L ⟶ M ⟶ N[1]` and `K ⟶ M ⟶ P ⟶ K[1]` be distinguished triangles, and `e : P ⟶ M` a
section of the second morphism `M ⟶ P` which is an isomorphism `P ≅ L` followed by `L ⟶ M`.  Then
`K` is a direct summand of `N[1]`. -/
private theorem nonempty_retract_of_section {T T' : Triangle C} (hT : T ∈ distTriang C)
    (hT' : T' ∈ distTriang C) (i : T'.obj₂ ≅ T.obj₃) {e : T'.obj₃ ⟶ T'.obj₂}
    (he : e ≫ T'.mor₂ = 𝟙 _) (η : T'.obj₃ ≅ T.obj₂) (hη : e ≫ i.hom = η.hom ≫ T.mor₂) :
    Nonempty (Retract T'.obj₁ (T.obj₁⟦(1 : ℤ)⟧)) := by
  obtain ⟨ρ, hρ⟩ := Triangle.coyoneda_exact₂ T' hT' (𝟙 _ - T'.mor₂ ≫ e) (by
    rw [Preadditive.sub_comp, Category.assoc, he, Category.id_comp, Category.comp_id, sub_self])
  have h₀ := comp_distTriang_mor_zero₁₂ _ hT'
  have : IsSplitEpi T'.mor₂ := ⟨⟨e, he⟩⟩
  have := T'.mono₁ hT' (T'.mor₃_eq_zero_of_epi₂ hT' inferInstance)
  have h₁ : T'.mor₁ ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono T'.mor₁, Category.assoc, ← hρ, Preadditive.comp_sub, ← Category.assoc, h₀]
    simp
  have h₂ : e ≫ ρ = 0 := by
    rw [← cancel_mono T'.mor₁, Category.assoc, ← hρ, Preadditive.comp_sub, ← Category.assoc, he]
    simp
  obtain ⟨σ, hσ⟩ := Triangle.yoneda_exact₃ T hT (i.inv ≫ ρ) (by
    rw [← cancel_epi η.hom, ← Category.assoc, ← hη, Category.assoc, i.hom_inv_id_assoc, h₂,
      comp_zero])
  exact ⟨⟨T'.mor₁ ≫ i.hom ≫ T.mor₃, σ, by
    rw [Category.assoc, Category.assoc, ← hσ, i.hom_inv_id_assoc, h₁]⟩⟩

end Triangulated

/-- Let `q` be essentially surjective and `q ⋙ Φ ≅ G`.  Then `Φ` is full if for each
`u : G(B) ⟶ G(D)` there are morphisms `a : M ⟶ B` and `b : M ⟶ D`, a section `e` of `G(a)` with
`G(b) ∘ e = u`, and a morphism `v` with `v ∘ q(a) = q(b)`. -/
private theorem full_of_exists_section {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {q : C ⥤ C'} [q.EssSurj] {Φ : C' ⥤ D} {G : C ⥤ D} (ν : q ⋙ Φ ≅ G)
    (H : ∀ (B D : C) (u : G.obj B ⟶ G.obj D), ∃ (M : C) (a : M ⟶ B) (b : M ⟶ D)
      (e : G.obj B ⟶ G.obj M) (v : q.obj B ⟶ q.obj D),
        q.map a ≫ v = q.map b ∧ e ≫ G.map a = 𝟙 _ ∧ e ≫ G.map b = u) : Φ.Full where
  map_surjective {X Y} w := by
    let α := q.objObjPreimageIso X
    let β := q.objObjPreimageIso Y
    obtain ⟨M, a, b, e, v, hv, ha, hb⟩ := H (q.objPreimage X) (q.objPreimage Y)
      (ν.inv.app _ ≫ Φ.map α.hom ≫ w ≫ Φ.map β.inv ≫ ν.hom.app _)
    have h : ν.inv.app _ ≫ Φ.map v ≫ ν.hom.app _ =
        ν.inv.app _ ≫ Φ.map α.hom ≫ w ≫ Φ.map β.inv ≫ ν.hom.app _ := by
      have h₁ := ν.inv.naturality a
      have h₂ := ν.hom.naturality b
      dsimp at h₁ h₂
      rw [← hb, ← Category.id_comp (ν.inv.app _ ≫ _), ← ha, Category.assoc, reassoc_of% h₁,
        ← Φ.map_comp_assoc, hv, h₂, Iso.inv_hom_id_app_assoc]
    have h' : Φ.map v = Φ.map α.hom ≫ w ≫ Φ.map β.inv :=
      (cancel_mono (ν.hom.app (q.objPreimage Y))).1
        (by simpa only [Category.assoc] using (cancel_epi (ν.inv.app _)).1 h)
    exact ⟨α.inv ≫ v ≫ β.hom, by simp [h', ← Φ.map_comp, ← Φ.map_comp_assoc]⟩

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X} {T : Set (Pts X)}

/-- **The truncations.**  Let `f : Y ⟶ X` be a proper morphism to a Noetherian algebraic space,
`L ∈ D^-_coh(Y)` supported in `|f|⁻¹(T)` and `c` an integer.  There are an object `M` of
`D^b_{coh,|f|⁻¹(T)}(Y)` and a distinguished triangle `N ⟶ L ⟶ M ⟶ N[1]` such that every morphism
from `L` to an object of `D^{≥c}(Y)` factors through `L ⟶ M`, and `Rf_*N[1]` lies in `D^{≤c-2}(X)`.
Here `M = τ^{≥c-r}L` for the bound `r` of Lemma 2.9 (1). -/
private theorem exists_truncation (hX : IsNoetherianSpace X) (hf : IsProperHom f) {L : D B S hS Y}
    (hL : DminusCoh Y L) (hs : supp Y L ⊆ ptsMap f ⁻¹' T) (c : ℤ) :
    ∃ (M : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (N : D B S hS Y) (j : N ⟶ L)
      (π : L ⟶ M.obj) (δ : M.obj ⟶ N⟦(1 : ℤ)⟧), Triangle.mk j π δ ∈ distTriang _ ∧
        (∀ (D' : D B S hS Y) (β : L ⟶ D'), D'.IsGE c → ∃ β' : M.obj ⟶ D', π ≫ β' = β) ∧
        (((push f).obj N)⟦(1 : ℤ)⟧).IsLE (c - 2) := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  obtain ⟨r, hr⟩ := exists_isLE_push f hX hf
  let m : ℤ := c - r
  have hN : ((TStructure.t.truncLT m).obj L).IsLE (m - 1) :=
    TStructure.t.isLE_truncLT_obj L m (m - 1) (sub_add_cancel m 1).ge
  have hT := TStructure.t.triangleLTGE_distinguished m L
  refine ⟨⟨(TStructure.t.truncGE m).obj L, dbCoh_truncGE_of_dminusCoh m hY hL,
    (supp_truncGE_subset m L).trans hs⟩, (TStructure.t.truncLT m).obj L, _, _, _, hT,
    fun D' β hD' ↦ ?_, ?_⟩
  · obtain ⟨β', hβ'⟩ := Triangle.yoneda_exact₂ _ hT β
      (TStructure.t.zero_of_isLE_of_isGE _ (m - 1) c (by lia) hN hD')
    exact ⟨β', hβ'.symm⟩
  · have h := (hr _ (BaseChange.dqc_of_dminusCoh (dminusCoh_truncLT m hL)) (m - 1) hN).2
    exact TStructure.t.isLE_shift _ (m - 1 + r) 1 (c - 2) (by lia)

/-- Two objects of `D^b_{coh,Z}(Y)`, and their direct images, lie in `D^{≥c}` for some `c`. -/
private theorem exists_isGE (hY : IsNoetherianSpace Y) {Z : Set (Pts Y)}
    (E F : (DbCohSupported Y Z).FullSubcategory) :
    ∃ c : ℤ, E.obj.IsGE c ∧ F.obj.IsGE c := by
  obtain ⟨-, a, ha⟩ := (Invariance.dbCoh_iff_dminusCoh_and_isGE hY _).1 E.property.1
  obtain ⟨-, b, hb⟩ := (Invariance.dbCoh_iff_dminusCoh_and_isGE hY _).1 F.property.1
  exact ⟨min a b, TStructure.t.isGE_of_ge E.obj _ a (min_le_left a b),
    TStructure.t.isGE_of_ge F.obj _ b (min_le_right a b)⟩

/-- **Lemma 4.5** (`lem:phantom-criterion`), the last claim: let `f : Y ⟶ X` be a proper morphism
of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `T ⊆ |X|` closed.  Every morphism of
`D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` is the composite of two such morphisms.

Source statement: "Moreover, every morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by
$\mathbf{R}f_\ast$ is the composite of two morphisms of
$D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by $\mathbf{R}f_\ast$." -/
@[paper Lan26m "lem:phantom-criterion" "(composites)"]
theorem exists_comp_eq_of_push_map_eq_zero_of_dbCohSupported (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (hT : IsClosed T)
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F)
    (hα : (push f).map α.hom = 0) :
    ∃ (K : _) (a : E ⟶ K) (b : K ⟶ F),
      a ≫ b = α ∧ (push f).map a.hom = 0 ∧ (push f).map b.hom = 0 := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  obtain ⟨c, -, hc⟩ := exists_isGE hY E F
  obtain ⟨C, θ, d, hC⟩ := distinguished_cocone_triangle ((pullPushAdj f).counit.app E.obj)
  obtain ⟨hC₁, hC₂⟩ := h.dminusCoh_and_isZero_push_cone_counit hX hf
    (dminusCoh_of_dbCoh hY E.property.1) hC
  obtain ⟨α', hα'⟩ := exists_comp_eq_of_push_map_eq_zero hC α.hom hα
  obtain ⟨M, N, j, π, δ, hM, hπ, hN⟩ := exists_truncation hX hf hC₁
    (supp_cone_counit_subset hC hT E.property.2) c
  obtain ⟨β, hβ⟩ := hπ F.obj α' hc
  refine ⟨M, ObjectProperty.homMk (θ ≫ π), ObjectProperty.homMk β, ?_, ?_, ?_⟩
  · ext
    exact (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hβ).trans hα')
  · exact ((push f).map_comp θ π).trans
      ((congrArg (· ≫ _) (hC₂.eq_zero_of_tgt _)).trans zero_comp)
  · have hT' := (push f).map_distinguished _ hM
    obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₃ _ hT' ((push f).map β) (hC₂.eq_of_src _ _)
    have h₀ : γ = 0 := TStructure.t.zero_of_isLE_of_isGE γ (c - 2) c (by lia) hN
      (Perfectness.isGE_push f _ c hc)
    exact hγ.trans ((congrArg (_ ≫ ·) h₀).trans comp_zero)

/-- The fibre `A` of `a` in the proof of Lemma 4.5: as `Rf_*(a)` has a section, `Rf_*A` is a direct
summand of `Rf_*(cone(π)) ∈ D^{≤c-2}(X)`.  Hence `Rf_*` kills every morphism from `A` to an object
of `D^{≥c}(Y)`. -/
private theorem push_map_comp_eq_zero {A' M E F N L : D B S hS Y} {c : ℤ}
    {j : N ⟶ L} {π : L ⟶ M} {δ : M ⟶ N⟦(1 : ℤ)⟧} (hM : Triangle.mk j π δ ∈ distTriang _)
    (hN : (((push f).obj N)⟦(1 : ℤ)⟧).IsLE (c - 2)) {k : A' ⟶ M} {a : M ⟶ E}
    {d : E ⟶ A'⟦(1 : ℤ)⟧} (hA : Triangle.mk k a d ∈ distTriang _) (b : M ⟶ F) (hF : F.IsGE c)
    (η : (push f).obj E ≅ (push f).obj L)
    (h : (η.hom ≫ (push f).map π) ≫ (push f).map a = 𝟙 _) :
    (push f).map (k ≫ b) = 0 := by
  obtain ⟨r⟩ := nonempty_retract_of_section ((push f).map_distinguished _ hM)
    ((push f).map_distinguished _ hA) (Iso.refl _) h η (Category.comp_id _)
  have h₀ : r.r ≫ (push f).map (k ≫ b) = 0 := TStructure.t.zero_of_isLE_of_isGE _ (c - 2) c
    (by lia) hN (Perfectness.isGE_push f _ c hF)
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) r.retract.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₀).trans comp_zero)))

/-- The construction in the proof of Lemma 4.5: for `u : Rf_*E ⟶ Rf_*F` there are morphisms
`a : M ⟶ E` and `b : M ⟶ F` of `D^b_{coh,|f|⁻¹(T)}(Y)` and a section `e` of `Rf_*(a)` with
`Rf_*(b) ∘ e = u`, such that `Rf_*` kills the composite of `b` with the fibre of `a`. -/
private theorem exists_section_push (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (hT : IsClosed T)
    (E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory)
    (u : (push f).obj E.obj ⟶ (push f).obj F.obj) :
    ∃ (M : _) (a : M ⟶ E) (b : M ⟶ F) (e : (push f).obj E.obj ⟶ (push f).obj M.obj),
      e ≫ (push f).map a.hom = 𝟙 _ ∧ e ≫ (push f).map b.hom = u ∧
        ∀ (A : _) (k : A ⟶ M) (d : E ⟶ A⟦(1 : ℤ)⟧), Triangle.mk k a d ∈ distTriang _ →
          (push f).map (k ≫ b).hom = 0 := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  obtain ⟨c, hE, hF⟩ := exists_isGE hY E F
  have hP := dminusCoh_push f hX hf _ (dminusCoh_of_dbCoh hY E.property.1)
  have := h.isIso_unit_app hf (BaseChange.dqc_of_dminusCoh hP)
  obtain ⟨M, N, j, π, δ, hM, hπ, hN⟩ := exists_truncation hX hf (dminusCoh_pull f hY hX _ hP)
    (supp_pull_subset f (supp_push_subset f hT E.property.2)) c
  obtain ⟨a, ha⟩ := hπ E.obj ((pullPushAdj f).counit.app E.obj) hE
  obtain ⟨b, hb⟩ := hπ F.obj ((pull f).map u ≫ (pullPushAdj f).counit.app F.obj) hF
  let η := asIso ((pullPushAdj f).unit.app ((push f).obj E.obj))
  have h₁ : (η.hom ≫ (push f).map π) ≫ (push f).map a = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp, ha]
    exact (pullPushAdj f).right_triangle_components E.obj
  refine ⟨M, ObjectProperty.homMk a, ObjectProperty.homMk b, η.hom ≫ (push f).map π, h₁, ?_,
    fun A k d hA ↦ push_map_comp_eq_zero hM hN
      ((DbCohSupported Y (ptsMap f ⁻¹' T)).ι.map_distinguished _ hA) b hF η h₁⟩
  have h₂ := (pullPushAdj f).homEquiv_unit (f := (pull f).map u ≫ (pullPushAdj f).counit.app F.obj)
  refine (Category.assoc _ _ _).trans ((congrArg (η.hom ≫ ·)
    (((push f).map_comp π b).symm.trans (congrArg (push f).map hb))).trans (h₂.symm.trans ?_))
  exact (Equiv.eq_symm_apply _).1 ((pullPushAdj f).homEquiv_counit _ _ u).symm

/-- **Lemma 4.5** (`lem:phantom-criterion`), the criterion: let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `T ⊆ |X|` closed.  The functor `Φ^T_f` is
fully faithful if and only if every morphism of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` factors
through an object of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Then $\Phi^T_f$ is fully
faithful if, and only if, every morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by
$\mathbf{R}f_\ast$ factors through an object of
$\ker(\mathbf{R}f_\ast) \cap D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$." -/
@[paper Lan26m "lem:phantom-criterion"]
theorem full_and_faithful_quotientPush_iff (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (hT : IsClosed T) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ↔
      ∀ (E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (α : E ⟶ F),
        (push f).map α.hom = 0 →
          ∃ (K : _) (_ : supportedKernel f T K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α := by
  have key {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F) :=
    (supportedKernel f T).map_eq_zero_iff_exists_fac (toSupportedQuotient f T) α
  constructor
  · rintro ⟨-, _⟩ E F α hα
    have h₀ : (supportedPush f hX hf hT).map α = 0 := by ext; exact hα
    have h₁ := (quotientPushIso f hX hf hT).hom.naturality α
    rw [h₀, comp_zero, Preadditive.IsIso.comp_right_eq_zero] at h₁
    exact (key α).1 ((quotientPush f hX hf hT).map_injective
      (h₁.trans ((quotientPush f hX hf hT).map_zero _ _).symm))
  · intro H
    have hfull : (quotientPush f hX hf hT).Full := by
      have : (toSupportedQuotient f T).EssSurj :=
        Localization.essSurj (toSupportedQuotient f T) (supportedKernel f T).trW
      refine full_of_exists_section (quotientPushIso f hX hf hT) fun E F u ↦ ?_
      obtain ⟨M, a, b, e, ha, hb, hk⟩ := exists_section_push hX hf h hT E F u.hom
      obtain ⟨A, k, d, hA⟩ := distinguished_cocone_triangle₁ a
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _
        ((toSupportedQuotient f T).map_distinguished _ hA) ((toSupportedQuotient f T).map b)
        (((toSupportedQuotient f T).map_comp k b).symm.trans
          ((key _).2 (H _ _ (k ≫ b) (hk A k d hA))))
      exact ⟨M, a, b, ObjectProperty.homMk e, v, hv.symm, by ext; exact ha, by ext; exact hb⟩
    exact ⟨hfull, faithful_quotientPush_of_full f hX hf hT⟩

end FourierMukai.DirectImageLocalization
