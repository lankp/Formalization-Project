/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.StructureUnit
public import FourierMukai.DirectImageLocalization.Defs
public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientAdjunction
import FourierMukai.BaseChange.BoundedCoherent.TrivialFibre

/-!
# The localization of the direct image along a composite

Let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of Noetherian algebraic spaces such that `a`
satisfies `𝒪_W ≅ Ra_*𝒪_V`, and let `T` be a closed subset of `|X|` such that `La^*` maps
`D^b_{coh,|b|⁻¹(T)}(W)` into `D^b_coh(V)`.  Then `Ra_*` induces an equivalence from the source of
`Φ^T_{b ∘ a}` to that of `Φ^T_b`, compatible with these two functors.

## Main definitions

* `FourierMukai.DirectImageLocalization.quotientPushComp`: the functor induced by `Ra_*`.
* `FourierMukai.DirectImageLocalization.quotientPushCompIso`: its composite with `Φ^T_b` is
  `Φ^T_{b ∘ a}`.

## Main results

* `FourierMukai.DirectImageLocalization.IsStructureUnitIso.isEquivalence_quotientPushComp`: it is an
  equivalence.
* `FourierMukai.DirectImageLocalization.IsStructureUnitIso.quotientPush_comp_iff`: `Φ^T_{b ∘ a}` is
  fully faithful, or an equivalence, if and only if `Φ^T_b` is.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 3.15.

## Tags

derived direct image, Verdier quotient, composition, equivalence
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform Pretriangulated

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W X : AlgebraicSpaces B S hS}

section Functor

variable (a : V ⟶ W) (b : W ⟶ X) (hW : IsNoetherianSpace W) (ha : IsProperHom a)
  {T : Set (Pts X)} (hT : IsClosed (ptsMap b ⁻¹' T))

/-- The preimage of `T` under `b ∘ a` is the preimage under `a` of the preimage under `b`. -/
theorem ptsMap_comp_preimage (T : Set (Pts X)) :
    ptsMap (a ≫ b) ⁻¹' T = ptsMap a ⁻¹' (ptsMap b ⁻¹' T) :=
  Set.ext fun q ↦ iff_of_eq (congrArg (· ∈ T) (BaseChange.ptsMap_comp_apply a b q))

/-- The direct image `Ra_* : D^b_{coh,|b ∘ a|⁻¹(T)}(V) ⥤ D^b_{coh,|b|⁻¹(T)}(W)`.  An abbreviation,
so that what holds for the restriction of a functor to full subcategories applies. -/
abbrev supportedPushComp : (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).FullSubcategory ⥤
    (DbCohSupported W (ptsMap b ⁻¹' T)).FullSubcategory :=
  (DbCohSupported W (ptsMap b ⁻¹' T)).lift ((DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).ι ⋙ push a)
    fun A ↦ dbCohSupported_push a hW ha hT _ (ptsMap_comp_preimage a b T ▸ A.property)

instance instCommShiftSupportedPushComp : (supportedPushComp a b hW ha hT).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_supportedPushComp : (supportedPushComp a b hW ha hT).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- An object of `D^b_{coh,|b ∘ a|⁻¹(T)}(V)` is sent to zero by `R(b ∘ a)_*` if and only if its
direct image `Ra_*` is sent to zero by `Rb_*`. -/
theorem supportedKernel_comp_eq :
    supportedKernel (a ≫ b) T =
      (supportedKernel b T).inverseImage (supportedPushComp a b hW ha hT) :=
  funext fun A ↦ propext
    (((BaseChange.pullPseudofunctor B S hS).pushComp a b).app A.obj).isZero_iff

/-- **Lemma 3.15** (`lem:composition-tor`), the functor
`D^b_{coh,|b ∘ a|⁻¹(T)}(V)/ker(R(b ∘ a)_*) ⥤ D^b_{coh,|b|⁻¹(T)}(W)/ker(Rb_*)` induced by `Ra_*`, for
a proper morphism `a` to a Noetherian algebraic space and a set `T` whose preimage in `|W|` is
closed.  It is exact (`isTriangulated_quotientPushComp`).

Source statement: "Then $\mathbf{R}a_\ast$ induces an exact equivalence
$D^b_{\operatorname{coh},|b \circ a|^{-1}(T)}(V)/\ker(\mathbf{R}(b \circ a)_\ast) \to
D^b_{\operatorname{coh},|b|^{-1}(T)}(W)/\ker(\mathbf{R}b_\ast)$."  That it is an equivalence is
`IsStructureUnitIso.isEquivalence_quotientPushComp`. -/
@[paper Lan26m "lem:composition-tor" "(functor)"]
def quotientPushComp : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T :=
  (supportedPushComp a b hW ha hT).mapVerdierQuotient (supportedKernel_comp_eq a b hW ha hT).le
    (toSupportedQuotient (a ≫ b) T) (toSupportedQuotient b T)

instance instCommShiftQuotientPushComp : (quotientPushComp a b hW ha hT).CommShift ℤ :=
  Functor.instCommShiftMapVerdierQuotient _ _ _ _

/-- The functor induced by `Ra_*` is exact. -/
instance isTriangulated_quotientPushComp : (quotientPushComp a b hW ha hT).IsTriangulated :=
  Functor.isTriangulated_mapVerdierQuotient _ _ _ _

variable (hX : IsNoetherianSpace X) (hb : IsProperHom b) (hT' : IsClosed T)

/-- The composite `Rb_* ∘ Ra_*` is `R(b ∘ a)_*` on the supported categories. -/
def supportedPushCompIso (hab : IsProperHom (a ≫ b)) :
    supportedPushComp a b hW ha hT ⋙ supportedPush b hX hb hT' ≅
      supportedPush (a ≫ b) hX hab hT' :=
  NatIso.ofComponents
    (fun A ↦ ObjectProperty.isoMk _
      (((BaseChange.pullPseudofunctor B S hS).pushComp a b).symm.app A.obj))
    fun m ↦ ObjectProperty.hom_ext _
      (((BaseChange.pullPseudofunctor B S hS).pushComp a b).inv.naturality m.hom)

/-- **Lemma 3.15** (`lem:composition-tor`), the compatibility: the composite of the functor induced
by `Ra_*` with `Φ^T_b` is isomorphic to `Φ^T_{b ∘ a}`.

Source statement: "Its composite with $\Phi^T_b$ is isomorphic to $\Phi^T_{b \circ a}$." -/
@[paper Lan26m "lem:composition-tor" "(compatibility)"]
def quotientPushCompIso (hab : IsProperHom (a ≫ b)) :
    quotientPushComp a b hW ha hT ⋙ quotientPush b hX hb hT' ≅ quotientPush (a ≫ b) hX hab hT' :=
  Localization.liftNatIso (toSupportedQuotient (a ≫ b) T) (supportedKernel (a ≫ b) T).trW
    (toSupportedQuotient (a ≫ b) T ⋙ quotientPushComp a b hW ha hT ⋙ quotientPush b hX hb hT')
    (toSupportedQuotient (a ≫ b) T ⋙ quotientPush (a ≫ b) hX hab hT') _ _ <|
    Functor.isoWhiskerRight (Functor.mapVerdierQuotientIso _ _ _ _) (quotientPush b hX hb hT') ≪≫
      Functor.isoWhiskerLeft (supportedPushComp a b hW ha hT) (quotientPushIso b hX hb hT') ≪≫
      supportedPushCompIso a b hW ha hT hX hb hT' hab ≪≫ (quotientPushIso (a ≫ b) hX hab hT').symm

end Functor

section Equivalence

variable {a : V ⟶ W} {b : W ⟶ X} (hW : IsNoetherianSpace W) (ha : IsProperHom a)
  (h : IsStructureUnitIso a) {T : Set (Pts X)} (hT : IsClosed (ptsMap b ⁻¹' T))
  (H : DbCohSupported W (ptsMap b ⁻¹' T) ≤ (DbCoh V).inverseImage (pull a))

/-- The derived pullback `La^* : D^b_{coh,|b|⁻¹(T)}(W) ⥤ D^b_{coh,|b ∘ a|⁻¹(T)}(V)`, if it preserves
bounded coherent complexes.  An abbreviation, so that what holds for the restriction of a functor to
full subcategories applies. -/
abbrev supportedPullComp : (DbCohSupported W (ptsMap b ⁻¹' T)).FullSubcategory ⥤
    (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).FullSubcategory :=
  (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).lift ((DbCohSupported W (ptsMap b ⁻¹' T)).ι ⋙ pull a)
    fun A ↦ ⟨H _ A.property,
      (supp_pull_subset a A.property.2).trans (ptsMap_comp_preimage a b T).superset⟩

instance instCommShiftSupportedPullComp : (supportedPullComp H).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_supportedPullComp : (supportedPullComp H).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- The adjunction `La^* ⊣ Ra_*` on the supported categories. -/
def supportedPullPushCompAdj : supportedPullComp H ⊣ supportedPushComp a b hW ha hT :=
  (pullPushAdj a).restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

include h in
/-- The unit of `La^* ⊣ Ra_*` on the supported categories is an isomorphism. -/
theorem IsStructureUnitIso.isIso_supportedPullPushCompAdj_unit_app
    (E : (DbCohSupported W (ptsMap b ⁻¹' T)).FullSubcategory) :
    IsIso ((supportedPullPushCompAdj hW ha hT H).unit.app E) := by
  have h₁ : IsIso ((pullPushAdj a).unit.app E.obj) := h.isIso_unit_app ha E.property.1.1.2
  have e := (pullPushAdj a).map_restrictFullyFaithful_unit_app
    (DbCohSupported W (ptsMap b ⁻¹' T)).fullyFaithfulι
    (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).fullyFaithfulι
    (L := supportedPullComp H) (R := supportedPushComp a b hW ha hT) (Iso.refl _) (Iso.refl _) E
  refine (isIso_iff_of_reflects_iso _ (DbCohSupported W (ptsMap b ⁻¹' T)).ι).1 ?_
  rw [supportedPullPushCompAdj, e]
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' ((push a).map_isIso _) inferInstance)

include h in
/-- The cone of the counit of `La^* ⊣ Ra_*` on the supported categories lies in the kernel of
`R(b ∘ a)_*`. -/
theorem IsStructureUnitIso.trW_supportedPullPushCompAdj_counit_app
    (E : (DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).FullSubcategory) :
    (supportedKernel (a ≫ b) T).trW ((supportedPullPushCompAdj hW ha hT H).counit.app E) := by
  have := h.isIso_supportedPullPushCompAdj_unit_app hW ha hT H
    ((supportedPushComp a b hW ha hT).obj E)
  obtain ⟨C, p, d, hC⟩ :=
    distinguished_cocone_triangle ((supportedPullPushCompAdj hW ha hT H).counit.app E)
  refine ⟨C, p, d, hC, ?_⟩
  have h₁ : IsIso ((supportedPushComp a b hW ha hT).map
      ((supportedPullPushCompAdj hW ha hT H).counit.app E)) :=
    IsIso.of_isIso_fac_left ((supportedPullPushCompAdj hW ha hT H).right_triangle_components E)
  have h₂ : IsZero ((supportedPushComp a b hW ha hT).obj C) := (Triangle.isZero₃_iff_isIso₁ _
    ((supportedPushComp a b hW ha hT).map_distinguished _ hC)).2 h₁
  rw [supportedKernel_comp_eq a b hW ha hT]
  exact ((DbCohSupported W (ptsMap b ⁻¹' T)).ι ⋙ push b).map_isZero h₂

include h H in
/-- **Lemma 3.15** (`lem:composition-tor`), the equivalence: let `a : V ⟶ W` be a proper morphism to
a Noetherian algebraic space that satisfies `𝒪_W ≅ Ra_*𝒪_V`, let `b : W ⟶ X` be a morphism, and let
`T` be a set of points of `X`, with closed preimage in `|W|`, such that `La^*` maps
`D^b_{coh,|b|⁻¹(T)}(W)` into `D^b_coh(V)`.  Then the functor induced by `Ra_*` is an equivalence.

Source statement: "Let $a\colon V \to W$ and $b\colon W \to X$ be proper morphisms of Noetherian
algebraic spaces. Suppose that $a$ satisfies
$\mathcal{O}_W \cong \mathbf{R}a_\ast\mathcal{O}_V$. Consider a closed subset $T \subseteq |X|$
such that $\mathbf{L}a^\ast$ maps $D^b_{\operatorname{coh},|b|^{-1}(T)}(W)$ into
$D^b_{\operatorname{coh}}(V)$ [...]. Then $\mathbf{R}a_\ast$ induces an exact equivalence
$D^b_{\operatorname{coh},|b \circ a|^{-1}(T)}(V)/\ker(\mathbf{R}(b \circ a)_\ast) \to
D^b_{\operatorname{coh},|b|^{-1}(T)}(W)/\ker(\mathbf{R}b_\ast)$."

The functor is `quotientPushComp`.  That `b` is proper and `X` Noetherian is not needed here. -/
@[paper Lan26m "lem:composition-tor"]
theorem IsStructureUnitIso.isEquivalence_quotientPushComp :
    (quotientPushComp a b hW ha hT).IsEquivalence := by
  let adj := supportedPullPushCompAdj hW ha hT H
  have hF : supportedKernel b T ≤ (supportedKernel (a ≫ b) T).inverseImage (supportedPullComp H) :=
    fun E hE ↦ by
      have := h.isIso_supportedPullPushCompAdj_unit_app hW ha hT H E
      rw [supportedKernel_comp_eq a b hW ha hT]
      exact (supportedKernel b T).prop_of_iso (asIso (adj.unit.app E)) hE
  have hG := (supportedKernel_comp_eq a b hW ha hT).le
  obtain ⟨_, _⟩ := (adj.full_and_faithful_mapVerdierQuotient_iff hF hG (toSupportedQuotient b T)
    (toSupportedQuotient (a ≫ b) T)).2 fun E ↦
      have := h.isIso_supportedPullPushCompAdj_unit_app hW ha hT H E
      (supportedKernel b T).trW_of_isIso (adj.unit.app E)
  obtain ⟨_, _⟩ := (adj.full_and_faithful_mapVerdierQuotient_rightAdjoint_iff hF hG
    (toSupportedQuotient b T) (toSupportedQuotient (a ≫ b) T)).2
      (h.trW_supportedPullPushCompAdj_counit_app hW ha hT H)
  let adj' := adj.mapVerdierQuotient hF hG (toSupportedQuotient b T) (toSupportedQuotient (a ≫ b) T)
  have : (quotientPushComp a b hW ha hT).Full := ‹_›
  have : (quotientPushComp a b hW ha hT).Faithful := ‹_›
  exact { essSurj := ⟨fun E ↦ ⟨_, ⟨(asIso (adj'.unit.app E)).symm⟩⟩⟩ }

include hW ha h H in
/-- **Lemma 3.15** (`lem:composition-tor`), the last claim: `Φ^T_{b ∘ a}` is fully faithful, or an
equivalence, if and only if `Φ^T_b` is.

Source statement: "Hence, $\Phi^T_{b \circ a}$ is fully faithful (resp.\ an equivalence) if, and
only if, $\Phi^T_b$ is such." -/
@[paper Lan26m "lem:composition-tor" "(full faithfulness)"]
theorem IsStructureUnitIso.quotientPush_comp_iff (hX : IsNoetherianSpace X) (hb : IsProperHom b)
    (hab : IsProperHom (a ≫ b)) (hT' : IsClosed T) :
    (((quotientPush (a ≫ b) hX hab hT').Full ∧ (quotientPush (a ≫ b) hX hab hT').Faithful) ↔
        (quotientPush b hX hb hT').Full ∧ (quotientPush b hX hb hT').Faithful) ∧
      ((quotientPush (a ≫ b) hX hab hT').IsEquivalence ↔
        (quotientPush b hX hb hT').IsEquivalence) := by
  have hT := hT'.preimage (continuous_pointsMap B S hS b.hom)
  have := h.isEquivalence_quotientPushComp hW ha hT H
  obtain ⟨h₁, h₂, h₃, -⟩ := Functor.full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff
    (quotientPushComp a b hW ha hT) (𝟭 _)
    (Functor.rightUnitor _ ≪≫ (quotientPushCompIso a b hW ha hT hX hb hT' hab).symm)
  refine ⟨and_congr h₁ h₂, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := h₁.1 inferInstance
    have := h₂.1 inferInstance
    have := h₃.1 inferInstance
    exact { }
  · have := h₁.2 inferInstance
    have := h₂.2 inferInstance
    have := h₃.2 inferInstance
    exact { }

end Equivalence

end FourierMukai.DirectImageLocalization
