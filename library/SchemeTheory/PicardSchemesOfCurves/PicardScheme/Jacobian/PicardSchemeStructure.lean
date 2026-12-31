/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardSchemeStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import SchemeTheory.ChowHomologyAndChernClasses.ClosedSubschemeDimension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.TensorComparison
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.GroupoidSchemes.Differentials
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import SchemeTheory.PicardSchemesOfCurves.Degree.LocallyConstant
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChartFull
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardRepresentable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeComponents
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.ProjectiveJacobian
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.RelativeCycles.SmoothSupportSpecialization
public import SchemeTheory.Varieties.Defs.Basic
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardZeroRepresentable
import SchemeTheory.Varieties.PicardScheme.Jacobian.PicardZeroAbelianVariety
import SchemeTheory.Varieties.PicardScheme.Jacobian.RepresentedPicardZero

/-!
# The structure of the Picard scheme of a curve

Let $X$ be a smooth proper curve over a field $k$ with a rational point $\sigma$, and let $P$ be a
group scheme that represents $\operatorname{Pic}_{X/k,\sigma}$. The class of $d \cdot \sigma$ is a
rational point of $P$ of degree $d$, so all components $P^d$ are isomorphic. If $P$ is smooth, then
$P^0$ is an abelian variety and so every $P^d$ is a proper variety. The rational points of $P^d$ are
the Picard classes of $X$ of degree $d$.

## Main definitions

* `DCAG.RigidifiedPicard.pointClassOf`: the Picard class of $X$ of a rational point of $P$.

## Main results

* `DCAG.RigidifiedPicard.exists_point_degree_eq`: the rational points of every degree.
* `DCAG.RigidifiedPicard.isProperVariety_degreeLocus`: $P^d$ is a proper variety.
* `DCAG.RigidifiedPicard.topologicalKrullDim_degreeLocus_eq`: the dimension of $P^d$.
* `DCAG.RigidifiedPicard.bijOn_pointClassOf`: the rational points of $P^d$.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

/-- A scheme over a field that is isomorphic to a proper variety is a proper variety. -/
theorem isProperVariety_of_iso {k : Type u} [Field k] {Y Z : Over (Spec (.of k))} (i : Y ≅ Z)
    [IsProperVariety k Z.hom] : IsProperVariety k Y.hom := by
  have hw : i.hom.left ≫ Z.hom = Y.hom := Over.w i.hom
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
  have : Nonempty Y.left := ⟨i.inv.left z⟩
  have : IsIntegral Y.left := isIntegral_of_isOpenImmersion i.hom.left
  rw [← hw]
  exact (isProperVariety_iff k _).2 ⟨⟨⟩, inferInstance⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
  (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (P : Grp (Over (Spec (.of k))))
  (e : yonedaGrp.obj P ≅ functor f σ hσ)

/-! ### The components -/

section Components

variable [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]

/-- The Picard scheme of a curve has a rational point of every degree. -/
theorem exists_point_degree_eq (d : ℤ) :
    ∃ r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X, ∀ s,
      relativeInvertibleDegreeHomAt (bcProj f (Over.mk (𝟙 (Spec (.of k)))))
        (topologicalKrullDim_fiber_bcProj_le f hdim _) s
          (classOfElt f σ hσ (homElt f σ hσ P e r)) = d := by
  obtain ⟨θ, hθ⟩ := exists_degree_eq f hdim σ hσ 1
  refine ⟨eltHom f σ hσ P e (mkElt f σ hσ _ (schemePullbackClass_bcSection_normalize f σ hσ _
    (DCAG.Picard.schemePullbackClass (pullback.fst f _) (d • θ)))), fun s ↦ ?_⟩
  rw [homElt_eltHom, classOfElt_mkElt, relativeInvertibleDegreeHomAt_normalize f σ hσ hdim,
    relativeInvertibleDegreeHomAt_fst f hdim, map_zsmul, hθ, Nat.cast_one, smul_eq_mul, mul_one]

/-- Every component $P^d$ is isomorphic to $P^0$ over $k$. -/
theorem nonempty_degreeLocusOver_iso_zero (d : ℤ) :
    Nonempty (degreeLocusOver f hdim σ hσ P e d ≅ degreeLocusOver f hdim σ hσ P e 0) := by
  obtain ⟨r, hr⟩ := exists_point_degree_eq f hdim σ hσ P e (-d)
  have h := nonempty_degreeLocus_iso f hdim σ hσ P e r hr d
  rwa [add_neg_cancel] at h

/-- If the Picard scheme $P$ is smooth, then every component $P^d$ is a proper variety over $k$. -/
theorem isProperVariety_degreeLocus [Smooth P.X.hom] (d : ℤ) :
    IsProperVariety k ((degreeLocus f hdim σ hσ P e d).ι ≫ P.X.hom) := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  have : Smooth (degreeLocusZeroGrp f hdim σ hσ P e).X.hom :=
    of_isZariskiLocalAtSource_degreeLocusZeroGrp f hdim σ hσ P e @Smooth ‹_›
  have : IsAbelianVariety k (degreeLocusZeroGrp f hdim σ hσ P e).X :=
    isAbelianVariety_of_iso_functorZero_field f hdim σ hσ (degreeLocusZeroGrpIso f hdim σ hσ P e)
      (isCurve_of_smoothOfRelativeDimension_one f).topologicalKrullDim_eq_one.le
  obtain ⟨i⟩ := nonempty_degreeLocusOver_iso_zero f hdim σ hσ P e d
  exact isProperVariety_of_iso (Z := (degreeLocusZeroGrp f hdim σ hσ P e).X) i

/-- Every component $P^d$ is nonempty. -/
theorem nonempty_degreeLocus (d : ℤ) : Nonempty (degreeLocus f hdim σ hσ P e d) := by
  obtain ⟨r, hr⟩ := exists_point_degree_eq f hdim σ hσ P e d
  obtain ⟨s⟩ : Nonempty (Over.mk (𝟙 (Spec (.of k)))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact ⟨⟨r.left s, (range_subset_degreeLocus_iff f hdim σ hσ P e r d).2 hr ⟨s, rfl⟩⟩⟩

/-- If the Picard scheme $P$ is smooth of relative dimension $g$, then every component $P^d$ has
dimension $g$. -/
theorem topologicalKrullDim_degreeLocus_eq {g : ℕ} [SmoothOfRelativeDimension g P.X.hom] (d : ℤ) :
    topologicalKrullDim (degreeLocus f hdim σ hσ P e d) = (g : WithBot ℕ∞) := by
  have := nonempty_degreeLocus f hdim σ hσ P e d
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension g) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : SmoothOfRelativeDimension g ((degreeLocus f hdim σ hσ P e d).ι ≫ P.X.hom) :=
    IsZariskiLocalAtSource.comp ‹_› _
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field g
    ((degreeLocus f hdim σ hσ P e d).ι ≫ P.X.hom)

end Components

/-! ### Rational points -/

/-- The morphism from $X$ to its base change along the identity of $\operatorname{Spec} k$. It is an
abbreviation, so that the results on `pullback.lift` apply. -/
abbrev toBcId : X ⟶ bc f (Over.mk (𝟙 (Spec (.of k)))) :=
  pullback.lift (𝟙 X) f (by simp)

omit [IsProper f] [Smooth f] in
/-- The projection of the base change along the identity of $\operatorname{Spec} k$ to $X$ is the
inverse of `toBcId f`. -/
theorem fst_toBcId : pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom ≫ toBcId f = 𝟙 _ := by
  have : IsIso (pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom) :=
    inferInstanceAs (IsIso (pullback.fst f (𝟙 (Spec (.of k)))))
  rw [← cancel_mono (pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom), Category.assoc,
    pullback.lift_fst, Category.comp_id, Category.id_comp]

/-- The Picard class of $X$ of a rational point of $P$. -/
def pointClassOf (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) : DCAG.Picard.ofScheme X :=
  DCAG.Picard.schemePullbackClass (toBcId f) (classOfElt f σ hσ (homElt f σ hσ P e r))

omit [IsProper f] [Smooth f] in
/-- The class of a rational point of $P$ is the pullback of its Picard class of $X$. -/
theorem schemePullbackClass_fst_pointClassOf (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) :
    DCAG.Picard.schemePullbackClass (pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom)
      (pointClassOf f σ hσ P e r) = classOfElt f σ hσ (homElt f σ hσ P e r) := by
  rw [pointClassOf, DCAG.Picard.schemePullbackClass_comp, fst_toBcId,
    DCAG.Picard.schemePullbackClass_id]

/-- The degree of the class of a rational point of $P$ is the degree of its Picard class of $X$. -/
theorem degree_pointClassOf (hdimX : topologicalKrullDim X ≤ 1)
    (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) (s : (Over.mk (𝟙 (Spec (.of k)))).left) :
    relativeInvertibleDegreeHomAt (bcProj f (Over.mk (𝟙 (Spec (.of k)))))
        (topologicalKrullDim_fiber_bcProj_le f hdim _) s
        (classOfElt f σ hσ (homElt f σ hσ P e r)) =
      invertibleCurveDegreeHom k f hdimX (pointClassOf f σ hσ P e r) := by
  rw [← schemePullbackClass_fst_pointClassOf, relativeInvertibleDegreeHomAt_fst f hdim]
  exact relativeInvertibleDegreeHomAt_eq_invertibleCurveDegreeHom f hdim hdimX _ _

/-- The map that sends a rational point of $P$ to its Picard class of $X$ is a bijection from the
rational points of $P^d$ to the Picard classes of $X$ of degree $d$. This is
[Stacks, Tag 0BA0] (2). -/
theorem bijOn_pointClassOf (hdimX : topologicalKrullDim X ≤ 1) (d : ℤ) :
    Set.BijOn (pointClassOf f σ hσ P e)
      {r | Set.range r.left ⊆ (degreeLocus f hdim σ hσ P e d : Set P.X.left)}
      {c | invertibleCurveDegreeHom k f hdimX c = d} := by
  have hmem (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) :
      Set.range r.left ⊆ (degreeLocus f hdim σ hσ P e d : Set P.X.left) ↔
        invertibleCurveDegreeHom k f hdimX (pointClassOf f σ hσ P e r) = d := by
    obtain ⟨s⟩ : Nonempty (Over.mk (𝟙 (Spec (.of k)))).left :=
      inferInstanceAs (Nonempty (PrimeSpectrum k))
    exact (range_subset_degreeLocus_iff f hdim σ hσ P e r d).trans
      ⟨fun h ↦ (degree_pointClassOf f hdim σ hσ P e hdimX r s).symm.trans (h s),
        fun h s ↦ (degree_pointClassOf f hdim σ hσ P e hdimX r s).trans h⟩
  refine ⟨fun r ↦ (hmem r).1, fun r _ r' _ h ↦ ?_, fun c hc ↦ ?_⟩
  · refine homElt_injective f σ hσ P e (ext_functor f σ hσ ?_)
    rw [← schemePullbackClass_fst_pointClassOf, h, schemePullbackClass_fst_pointClassOf]
  · let r := eltHom f σ hσ P e (mkElt f σ hσ (DCAG.Picard.schemePullbackClass
      (pullback.fst f (Over.mk (𝟙 (Spec (.of k)))).hom) c) (DCAG.Picard.eq_zero_of_isField k _))
    have hr : pointClassOf f σ hσ P e r = c := by
      rw [pointClassOf, homElt_eltHom, classOfElt_mkElt, DCAG.Picard.schemePullbackClass_comp,
        pullback.lift_fst, DCAG.Picard.schemePullbackClass_id]
    exact ⟨r, (hmem r).2 (hr.symm ▸ hc), hr⟩

end DCAG.RigidifiedPicard

end
