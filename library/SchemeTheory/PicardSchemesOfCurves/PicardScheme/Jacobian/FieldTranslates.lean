/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/FieldTranslates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldFibreCondition
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChart
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Representability.GroupSchemeCriterion
import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField
import SchemeTheory.PicardSchemesOfCurves.Curves.PrescribedLowCohomologyFieldExtension

/-!
# Rational points move the points of the Picard functor of a curve into the chart

Let $X$ be a smooth proper curve over a separably closed field $k$ with a rational point, and let
$F$ be the subfunctor of $\operatorname{Pic}_{X/k,\sigma}$ of the classes with invertible direct
image. For every extension $K/k$ and every element $x$ of $\operatorname{Pic}_{X/k,\sigma}(K)$ there
is an element $r$ of $\operatorname{Pic}_{X/k,\sigma}(k)$ with $r + x \in F(K)$.

## Main results

* `DCAG.RigidifiedPicard.hasInvertibleDirectImage_of_finrank`: the condition over a field.
* `DCAG.RigidifiedPicard.exists_translate_mem_cohomologySubfunctor`: the translation.

## References

* [Stacks Project, Tag 0B9Y](https://stacks.math.columbia.edu/tag/0B9Y)
* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
  [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]

omit [Smooth f] in
/-- The base change of a smooth proper curve to a field has dimension at most one. -/
theorem topologicalKrullDim_bc_spec_le {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k)) :
    topologicalKrullDim (bc f (Over.mk g)) ≤ 1 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let : Algebra k K := φ.hom.toAlgebra
  have := isCurve_of_smoothOfRelativeDimension_one f
  exact topologicalKrullDim_pullback_le_one k K f

/-- A Picard class of the base change $X_K$ with $h^0 = 1$ and $h^1 = 0$ has an invertible direct
image in degree zero. -/
theorem hasInvertibleDirectImage_of_finrank (K : Type u) [Field K] [Algebra k K]
    (c : DCAG.Picard.ofScheme (bc f (fieldExtensionPoint k K)))
    (h0 : Module.finrank K (cohomologyOverField K (bcProj f (fieldExtensionPoint k K))
      (DCAG.Picard.picardRepresentative _ c).obj 0) = 1)
    (h1 : IsZero (cohomologyOverField K (bcProj f (fieldExtensionPoint k K))
      (DCAG.Picard.picardRepresentative _ c).obj 1)) :
    HasInvertibleDirectImage f (fieldExtensionPoint k K) c := by
  obtain ⟨hF, hflat⟩ := isFinitePresentation_and_isFlatOver_of_isInvertible
    (bcProj f (fieldExtensionPoint k K)) _ (DCAG.Picard.picardRepresentative _ c).property
  refine hasDerivedPushforwardRank_of_finrank K (bcProj f (fieldExtensionPoint k K))
    (finitePresentation_bcProj f _) _ hF hflat 0 1 h0 fun j hj ↦ ?_
  have hz : IsZero (cohomologyOverField K (bcProj f (fieldExtensionPoint k K))
      (DCAG.Picard.picardRepresentative _ c).obj j) := by
    obtain rfl | hj := (Nat.one_le_iff_ne_zero.2 hj).eq_or_lt
    · exact h1
    · exact isZero_cohomologyOverField_of_topologicalKrullDim_le K _ _ (d := 1)
        (topologicalKrullDim_bc_spec_le f _) hj
  have := ModuleCat.subsingleton_of_isZero hz
  exact Module.finrank_zero_of_subsingleton

/-- Let $k$ be separably closed, let $K/k$ be a field extension and let $x$ be an element of
$\operatorname{Pic}_{X/k,\sigma}(K)$. Then there is an element $r$ of
$\operatorname{Pic}_{X/k,\sigma}(k)$ such that the direct image of $r + x$ is invertible in degree
zero. -/
theorem exists_translate_mem_cohomologySubfunctor [IsSepClosed k] (σ : Spec (.of k) ⟶ X)
    (hσ : σ ≫ f = 𝟙 _) (K : Type u) [Field K] [Algebra k K]
    (x : (functor f σ hσ ⋙ forget GrpCat).obj (op (fieldExtensionPoint k K))) :
    ∃ r : (functor f σ hσ ⋙ forget GrpCat).obj (op (Over.mk (𝟙 (Spec (.of k))))),
      (functor f σ hσ).map (Over.homMk (fieldExtensionPoint k K).hom).op r * x ∈
        (cohomologySubfunctor f σ hσ 0).obj (op (fieldExtensionPoint k K)) := by
  have := isCurve_of_smoothOfRelativeDimension_one f
  obtain ⟨c, h0, h1⟩ := exists_finrank_cohomologyOverField_add_schemePullbackClass_eq_one k K f
    (classOfElt f σ hσ x)
  let g : fieldExtensionPoint k K ⟶ Over.mk (𝟙 (Spec (.of k))) :=
    Over.homMk (fieldExtensionPoint k K).hom
  let r := mkElt f σ hσ _ (schemePullbackClass_bcSection_normalize f σ hσ (Over.mk (𝟙 _))
    (DCAG.Picard.schemePullbackClass (pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom) c))
  have hr : classOfElt f σ hσ ((functor f σ hσ ⋙ forget GrpCat).map g.op r) =
      DCAG.Picard.schemePullbackClass (pullback.fst f (fieldExtensionPoint k K).hom) c := by
    rw [functor_map_val, classOfElt_mkElt, normalize_bcMap, DCAG.Picard.schemePullbackClass_comp,
      bcMap_fst]
    exact normalize_eq_self f σ hσ _ _ (DCAG.Picard.eq_zero_of_isField K _)
  refine ⟨r, (isCohomologyClass_zero_iff f _ _).2 ?_⟩
  have hrx := (classOfElt_mul f σ hσ ((functor f σ hσ ⋙ forget GrpCat).map g.op r) x).trans
    ((congrArg (· + _) hr).trans (add_comm _ _))
  exact hrx ▸ hasInvertibleDirectImage_of_finrank f K _ h0 h1

end DCAG.RigidifiedPicard

end
