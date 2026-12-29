/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Composition
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitTensor

/-!
# The functor on the quotient for a composite whose first morphism has a split unit

Let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of Noetherian algebraic spaces and `T ⊆ |X|` a
closed subset.  If the unit `𝒪_W ⟶ Ra_*𝒪_V` has a left inverse, then every object of
`D^b_{coh,|b|⁻¹(T)}(W)` is a direct summand of the direct image of an object of
`D^b_{coh,|b ∘ a|⁻¹(T)}(V)`, a truncation of its inverse image.  Hence `Φ^T_b` is fully faithful if
`Φ^T_{b ∘ a}` is full.

## Main results

* `DCAG.DirectImageLocalization.exists_nonempty_retract_push`: the direct summands.
* `DCAG.DirectImageLocalization.exists_isTriangulated_nonempty_comp_quotientPush_iso`,
  `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_comp`,
  `DCAG.DirectImageLocalization.essImage_quotientPush_comp_le`,
  `DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_comp`,
  `DCAG.DirectImageLocalization.hasRetractDenseImage_quotientPush_of_comp`:
  [Lan26m, Lemma 3.16].

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 3.16.

## Tags

derived direct image, Verdier quotient, direct summand, fully faithful functor
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W X : AlgebraicSpaces B S hS}

/-! ### Direct summands of direct images -/

/-- Let `a : V ⟶ W` be a proper morphism of Noetherian algebraic spaces such that the unit
`𝒪_W ⟶ Ra_*𝒪_V` has a left inverse.  Then every object `E` of `D^b_{coh,Z}(W)` is a direct summand
of `Ra_*E'` for some `E'` in `D^b_{coh,|a|⁻¹(Z)}(V)`: for `E` in `D^{≥ c}(W)` and `r` such that
`Ra_*` maps `D^{≤ 0}_{qc}(V)` into `D^{≤ r}_{qc}(W)`, the truncation `E' = τ^{≥ c - r}La^*E` has
this property. -/
theorem exists_nonempty_retract_push {a : V ⟶ W} (hW : IsNoetherianSpace W) (ha : IsProperHom a)
    (h : IsSplitMono (structureUnit a)) {Z : Set (Pts W)} {E : D B S hS W}
    (hE : DbCohSupported W Z E) :
    ∃ E', DbCohSupported V (ptsMap a ⁻¹' Z) E' ∧ Nonempty (Retract E ((push a).obj E')) := by
  have hV := BaseChange.isNoetherianSpace_of_isProperHom a hW ha
  obtain ⟨r, hr⟩ := exists_isLE_push a hW ha
  obtain ⟨⟨c, -, hc, -⟩, hq⟩ := (Perfectness.dbqc_iff _).1 hE.1.1
  let P := (pull a).obj E
  have hP : DminusCoh V P := dminusCoh_pull a hV hW E (dminusCoh_of_dbCoh hW hE.1)
  refine ⟨(TStructure.t.truncGE (c - r)).obj P, ⟨dbCoh_truncGE_of_dminusCoh _ hV hP,
    (supp_truncGE_subset _ P).trans (supp_pull_subset a hE.2)⟩, ?_⟩
  -- a left inverse of the unit at `E`
  have := isSplitMono_unit_app a (isQuasiCompact_of_isProper ha) (isQuasiSeparated_of_isProper ha)
    h hq
  let l := retraction ((pullPushAdj a).unit.app E)
  -- it factors through the direct image of the truncation
  have hT := (push a).map_distinguished _ (TStructure.t.triangleLTGE_distinguished (c - r) P)
  have hl : (push a).map ((TStructure.t.truncLTι (c - r)).app P) ≫ l = 0 := by
    have h₁ := (hr _ (BaseChange.dqc_of_dminusCoh (dminusCoh_truncLT (c - r) hP)) (c - r - 1)
      (inferInstanceAs (((TStructure.t.truncLT (c - r)).obj P).IsLE (c - r - 1)))).2
    exact TStructure.t.zero_of_isLE_of_isGE _ (c - r - 1 + r) c (by lia) h₁ hc
  obtain ⟨p, hp⟩ := Triangle.yoneda_exact₂ _ hT l hl
  exact ⟨⟨(pullPushAdj a).unit.app E ≫ (push a).map ((TStructure.t.truncGEπ (c - r)).app P), p,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp.symm).trans
      (IsSplitMono.id ((pullPushAdj a).unit.app E)))⟩⟩

/-! ### The functors on the quotients -/

section Quotient

variable {a : V ⟶ W} {b : W ⟶ X} (hX : IsNoetherianSpace X) (ha : IsProperHom a)
  (hb : IsProperHom b) {T : Set (Pts X)} (hT : IsClosed T)

/-- **Lemma 3.16 (1)** (`lem:composition-full-functor`): for proper morphisms `a : V ⟶ W` and
`b : W ⟶ X` of Noetherian algebraic spaces and a closed subset `T ⊆ |X|`, the functor `Ra_*` induces
an exact functor `Ψ` on the quotients, with `Φ^T_b ∘ Ψ ≅ Φ^T_{b ∘ a}`.  It is `quotientPushComp`.

Source statement: "The functor $\mathbf{R}a_\ast$ induces an exact functor
$\Psi\colon D^b_{\operatorname{coh},|b \circ a|^{-1}(T)}(V)/\ker(\mathbf{R}(b \circ a)_\ast) \to
D^b_{\operatorname{coh},|b|^{-1}(T)}(W)/\ker(\mathbf{R}b_\ast)$. Moreover,
$\Phi^T_b \circ \Psi \cong \Phi^T_{b \circ a}$."  The hypothesis on the unit
`𝒪_W ⟶ Ra_*𝒪_V` is not used. -/
@[paper Lan26m "lem:composition-full-functor"]
theorem exists_isTriangulated_nonempty_comp_quotientPush_iso (hW : IsNoetherianSpace W) :
    ∃ (Ψ : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient (a ≫ b) T ⋙ Ψ ≅
        supportedPushComp a b hW ha (hT.preimage (continuous_pointsMap B S hS b.hom)) ⋙
          toSupportedQuotient b T) ∧
      Nonempty (Ψ ⋙ quotientPush b hX hb hT ≅
        quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT) :=
  have hT' := hT.preimage (continuous_pointsMap B S hS b.hom)
  ⟨quotientPushComp a b hW ha hT', inferInstance, inferInstance,
    ⟨Functor.mapVerdierQuotientIso _ _ _ _⟩, ⟨quotientPushCompIso a b hW ha hT' hX hb hT⟩⟩

/-- The functor `Ψ` has dense image if the unit `𝒪_W ⟶ Ra_*𝒪_V` has a left inverse. -/
theorem hasRetractDenseImage_quotientPushComp (hW : IsNoetherianSpace W)
    (h : IsSplitMono (structureUnit a)) (hT' : IsClosed (ptsMap b ⁻¹' T)) :
    (quotientPushComp a b hW ha hT').HasRetractDenseImage := by
  refine (Functor.hasRetractDenseImage_iff _).2 fun K ↦ ?_
  have := Localization.essSurj (toSupportedQuotient b T) (supportedKernel b T).trW
  obtain ⟨E', hE', ⟨r⟩⟩ := exists_nonempty_retract_push hW ha h
    ((toSupportedQuotient b T).objPreimage K).property
  let A : (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).FullSubcategory :=
    ⟨E', (ptsMap_comp_preimage a b T).symm ▸ hE'⟩
  let r' : Retract ((toSupportedQuotient b T).objPreimage K)
      ((supportedPushComp a b hW ha hT').obj A) :=
    ⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, ObjectProperty.hom_ext _ r.retract⟩
  let e : toSupportedQuotient (a ≫ b) T ⋙ quotientPushComp a b hW ha hT' ≅
      supportedPushComp a b hW ha hT' ⋙ toSupportedQuotient b T :=
    Functor.mapVerdierQuotientIso _ _ _ _
  exact ⟨(toSupportedQuotient (a ≫ b) T).obj A,
    ⟨(Retract.ofIso ((toSupportedQuotient b T).objObjPreimageIso K).symm).trans
      ((r'.map (toSupportedQuotient b T)).trans (.ofIso (e.symm.app A)))⟩⟩

/-- **Lemma 3.16 (2)** (`lem:composition-full-full`): let `a : V ⟶ W` and `b : W ⟶ X` be proper
morphisms of Noetherian algebraic spaces such that the unit `𝒪_W ⟶ Ra_*𝒪_V` has a left inverse, and
let `T ⊆ |X|` be a closed subset.  If `Φ^T_{b ∘ a}` is full, then `Φ^T_b` is fully faithful.

Source statement: "Let $a\colon V \to W$ and $b\colon W \to X$ be proper morphisms of Noetherian
algebraic spaces. Suppose that the unit $\mathcal{O}_W \to \mathbf{R}a_\ast\mathcal{O}_V$ has a left
inverse in $D(W)$ [...]. Consider a closed subset $T \subseteq |X|$. [...] If
$\Phi^T_{b \circ a}$ is full, then $\Phi^T_b$ is fully faithful." -/
@[paper Lan26m "lem:composition-full-full"]
theorem full_and_faithful_quotientPush_of_comp (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT).Full] :
    (quotientPush b hX hb hT).Full ∧ (quotientPush b hX hb hT).Faithful := by
  have hW := BaseChange.isNoetherianSpace_of_isProperHom b hX hb
  have hT' := hT.preimage (continuous_pointsMap B S hS b.hom)
  have : (quotientPushComp a b hW ha hT' ⋙ quotientPush b hX hb hT).Full :=
    .of_iso (quotientPushCompIso a b hW ha hT' hX hb hT).symm
  have : (quotientPush b hX hb hT).Full :=
    (hasRetractDenseImage_quotientPushComp ha hW h hT').full_of_comp
  exact ⟨this, faithful_quotientPush_of_full b hX hb hT⟩

/-- **Lemma 3.16 (3)** (`lem:composition-full-image`): the essential image of `Φ^T_b` contains the
essential image of `Φ^T_{b ∘ a}`.

Source statement: "The essential image of $\Phi^T_b$ contains the essential image of
$\Phi^T_{b \circ a}$."  The hypothesis on the unit `𝒪_W ⟶ Ra_*𝒪_V` is not used. -/
@[paper Lan26m "lem:composition-full-image"]
theorem essImage_quotientPush_comp_le :
    (quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT).essImage ≤
      (quotientPush b hX hb hT).essImage := by
  rintro K ⟨A, ⟨e⟩⟩
  have hW := BaseChange.isNoetherianSpace_of_isProperHom b hX hb
  have hT' := hT.preimage (continuous_pointsMap B S hS b.hom)
  exact ⟨(quotientPushComp a b hW ha hT').obj A,
    ⟨(quotientPushCompIso a b hW ha hT' hX hb hT).app A ≪≫ e⟩⟩

/-- **Lemma 3.16** (`lem:composition-full`), the last claim for equivalences: if the unit
`𝒪_W ⟶ Ra_*𝒪_V` has a left inverse and `Φ^T_{b ∘ a}` is an equivalence, then so is `Φ^T_b`.

Source statement: "In particular, if $\Phi^T_{b \circ a}$ is an equivalence (resp.\ fully faithful
with dense image), then so is $\Phi^T_b$." -/
@[paper Lan26m "lem:composition-full" "(equivalence)"]
theorem isEquivalence_quotientPush_of_comp (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT).IsEquivalence] :
    (quotientPush b hX hb hT).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_quotientPush_of_comp hX ha hb hT h
  exact { essSurj := ⟨fun K ↦ essImage_quotientPush_comp_le hX ha hb hT _
    (Functor.EssSurj.mem_essImage (quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT) K)⟩ }

/-- **Lemma 3.16** (`lem:composition-full`), the last claim for dense images: if `Φ^T_{b ∘ a}` has
dense image, then so has `Φ^T_b`.  With `full_and_faithful_quotientPush_of_comp`, if the unit
`𝒪_W ⟶ Ra_*𝒪_V` has a left inverse and `Φ^T_{b ∘ a}` is fully faithful with dense image, then so is
`Φ^T_b`.

Source statement: "In particular, if $\Phi^T_{b \circ a}$ is an equivalence (resp.\ fully faithful
with dense image), then so is $\Phi^T_b$." -/
@[paper Lan26m "lem:composition-full" "(dense image)"]
theorem hasRetractDenseImage_quotientPush_of_comp
    (h : (quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT).HasRetractDenseImage) :
    (quotientPush b hX hb hT).HasRetractDenseImage :=
  h.of_essImage_le (essImage_quotientPush_comp_le hX ha hb hT)

end Quotient

end DCAG.DirectImageLocalization
