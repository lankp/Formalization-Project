/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Composition
import TriangulatedCategories.VerdierLocalization.VerdierQuotientPreimage

/-!
# The localization along a composite whose first morphism gives an equivalence

Let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of Noetherian algebraic spaces and `T` a closed
subset of `|X|` such that the functor `Φ^{|b|⁻¹(T)}_a` is an equivalence.  Then `Ra_*` induces an
equivalence from the source of `Φ^T_{b ∘ a}` to that of `Φ^T_b`.  Hence `Φ^T_{b ∘ a}` is an
equivalence if and only if `Φ^T_b` is.

## Main results

* `DCAG.DirectImageLocalization.isEquivalence_quotientPush_comp_iff`: if the functor on the
  quotients for `a` is an equivalence, then the one for `b ∘ a` is an equivalence if and only if the
  one for `b` is (Lemma B.7).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma B.7.

## Tags

derived direct image, Verdier quotient, composition, equivalence
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform Pretriangulated

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W X : AlgebraicSpaces B S hS}

/-- The kernel of `Ra_*` on `D^b_{coh,Z}(V)` is a triangulated subcategory, for every set `Z` of
points of `V`. -/
private instance isTriangulated_kernel_ι_comp_push (a : V ⟶ W) (Z : Set (Pts V)) :
    ((DbCohSupported V Z).ι ⋙ push a).kernel.IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- The equivalence `Φ^Z_a` as an exact equivalence on the Verdier quotient of
`D^b_{coh,Z'}(V)`, for a set `Z'` that equals `|a|⁻¹(Z)`. -/
private theorem exists_isEquivalence_comp_iso {a : V ⟶ W} (hW : IsNoetherianSpace W)
    (ha : IsProperHom a) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (h : (quotientPush a hW ha hZ).IsEquivalence) {Z' : Set (Pts V)} (e : Z' = ptsMap a ⁻¹' Z)
    (H : ∀ A : (DbCohSupported V Z').FullSubcategory,
      DbCohSupported W Z (((DbCohSupported V Z').ι ⋙ push a).obj A)) :
    ∃ (Φ : ((DbCohSupported V Z').ι ⋙ push a).kernel.verdierQuotient ⥤
        (DbCohSupported W Z).FullSubcategory) (_ : Φ.CommShift ℤ),
      Φ.IsTriangulated ∧ Φ.IsEquivalence ∧
        Nonempty (((DbCohSupported V Z').ι ⋙ push a).kernel.trW.Q ⋙ Φ ≅
          (DbCohSupported W Z).lift ((DbCohSupported V Z').ι ⋙ push a) H) := by
  subst e
  exact ⟨quotientPush a hW ha hZ, inferInstance, inferInstance, h, ⟨quotientPushIso a hW ha hZ⟩⟩

/-- **Lemma B.7** (`lem:cd2-composition`): let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of
Noetherian algebraic spaces and `T ⊆ |X|` a closed subset.  If `Φ^{|b|⁻¹(T)}_a` is an equivalence,
then `Φ^T_{b ∘ a}` is an equivalence if and only if `Φ^T_b` is.

Source statement: "Let $a\colon V \to W$ and $b\colon W \to X$ be proper morphisms of Noetherian
algebraic spaces and $T \subseteq |X|$ be a closed subset. Suppose that $\Phi^{|b|^{-1}(T)}_a$ is an
equivalence. Then $\Phi^T_{b \circ a}$ is an equivalence if, and only if, $\Phi^T_b$ is an
equivalence."

That `V` is Noetherian follows from the other hypotheses.  That `|b|⁻¹(T)` is closed also follows;
it is an argument because the functor `Φ^{|b|⁻¹(T)}_a` depends on it. -/
@[paper Lan26m "lem:cd2-composition"]
theorem isEquivalence_quotientPush_comp_iff {a : V ⟶ W} {b : W ⟶ X} (hW : IsNoetherianSpace W)
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) (hbT : IsClosed (ptsMap b ⁻¹' T))
    (h : (quotientPush a hW ha hbT).IsEquivalence) :
    (quotientPush (a ≫ b) hX (isProperHom_comp ha hb) hT).IsEquivalence ↔
      (quotientPush b hX hb hT).IsEquivalence := by
  obtain ⟨Φ, _, _, _, ⟨α⟩⟩ := exists_isEquivalence_comp_iso hW ha hbT h
    (ptsMap_comp_preimage a b T) (fun A ↦ (supportedPushComp a b hW ha hbT).obj A |>.property)
  have hK := supportedKernel_comp_eq a b hW ha hbT
  have : (quotientPushComp a b hW ha hbT).IsEquivalence :=
    Functor.isEquivalence_mapVerdierQuotient_of_isEquivalence
      (A := ((DbCohSupported V (ptsMap (a ≫ b) ⁻¹' T)).ι ⋙ push a).kernel) _ hK
      (fun A hA ↦ hK ▸ (push b).map_isZero hA) _ Φ α (toSupportedQuotient (a ≫ b) T)
      (toSupportedQuotient b T)
  have e := quotientPushCompIso a b hW ha hbT hX hb hT
  refine ⟨fun _ ↦ ?_, fun _ ↦ Functor.isEquivalence_of_iso e⟩
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (quotientPushComp a b hW ha hbT) _

end DCAG.DirectImageLocalization
