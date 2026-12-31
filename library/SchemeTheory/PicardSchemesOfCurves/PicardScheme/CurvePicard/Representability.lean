/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/Representability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.CategoryTheory.Subfunctor.Image
public import SchemeTheory.AlgebraicCurves.PrescribedLowCohomologyBaseChange
public import SchemeTheory.Divisors.PicardScheme.CurvePicard.CardinalBound
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.PicardSchemesOfCurves.Curves.BaseChangeTwistLowCohomology
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ProperCurve
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.Normalized
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.NormalizedRepresentable
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic

/-!
# Translating a class on a curve into the normalized subfunctor

Let $X$ be a smooth projective curve over a field $k$ with a rational point. The Hilbert scheme of
relative effective divisors of degree $g$ on $X$ lies in the site. If $k$ is separably closed, every
element of $\operatorname{Pic}_{X/k}(T)$ has, near every point of $T$, a translate by an element of
$\operatorname{Pic}_{X/k}(k)$ in the normalized subfunctor.

## Main results

* `DCAG.PicardFunctor.exists_hilbertScheme`: the Hilbert scheme as an object of the site.
* `DCAG.PicardFunctor.exists_translate_mem_curveNormalizedLocus`: the translation.

## References

* [Stacks Project, Tag 0B9Y](https://stacks.math.columbia.edu/tag/0B9Y)
* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Cardinal
open DCAG.PicardCurve

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]

include hk in
/-- A proper scheme over `k` lies in the site. -/
private theorem contains_of_isProper {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g] :
    B.Contains Y :=
  lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact g) hk

omit [GeometricallyIrreducible (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)] in
/-- **The Hilbert functor `Hilb^g_{X/k}` of a smooth proper curve of genus `g` is represented by a
scheme in the site.** -/
theorem exists_hilbertScheme : ∃ (H : BigFppfOver B (Spec (.of k)) hk),
    Nonempty (DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f))) := by
  obtain ⟨⟨H₀, hH₀⟩⟩ := DCAG.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve k
    (B.inclusion.map f) (genus (B.inclusion.map f))
  have : IsProper H₀.hom := (DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k
    (B.inclusion.map f) _ H₀ hH₀).2
  exact ⟨Over.mk (ObjectProperty.homMk (X := B.obj (contains_of_isProper B hk H₀.hom))
    (Y := B.obj hk) H₀.hom), ⟨hH₀⟩⟩

/-- Let `p : Z ⟶ X` be a morphism and let `z` be a Picard class of `Z`. The class of the twist of
the module of `z` by the pullback of an invertible module `L₀` on `X` is the sum of `z` and the
pullback of the class of `L₀`. -/
private theorem exists_picardClass_baseChangeTwist_eq {X Z : Scheme.{u}} (p : Z ⟶ X)
    (z : DCAG.Picard.ofScheme Z) (L₀ : X.Modules)
    (hL₀ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀) :
    ∃ h : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
        (baseChangeTwist p (rep z) L₀),
      DCAG.SheafOfModules.picardClass _ _ _ h = z + DCAG.Picard.schemePullbackClass p
        (DCAG.SheafOfModules.picardClass _ _ L₀ hL₀) := by
  have hz := (DCAG.Picard.picardRepresentative Z.toRingedSpace z).property
  have : DCAG.Ample.IsInvertibleModule X L₀ := hL₀
  have hp : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback p).obj L₀) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback p L₀
  have h := @DCAG.SheafOfModules.tensorProduct_isInvertible _ _ _ Z.presheaf Z.ringCatSheaf.2 _ _ _
    _
    hz hp
  refine ⟨h, (DCAG.SheafOfModules.picardClass_tensorSheaf _ _ (rep z) _ hz hp h).symm.trans ?_⟩
  refine congrArg₂ (· + ·) (DCAG.Picard.classOf_picardRepresentative _ _) ?_
  exact ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
    ⟨(DCAG.ProjectiveBundleQuotients.pullbackIso p).app L₀⟩).trans
      (DCAG.Picard.pullbackClass_classOf p.toLRSHom.toShHom L₀ hL₀).symm

omit [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)] in
/-- **Translation into the normalized subfunctor.** Let `k` be separably closed. For every element
`ξ` of `Pic_{X/k}(T)` and every point `t` of `T` there is an element `g` of `Pic_{X/k}(k)` such that
`g + ξ` is normalized at `t`. -/
theorem exists_translate_mem_curveNormalizedLocus [IsSepClosed k] (σ : Spec (.of k) ⟶ X)
    (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
    (T : BigFppfOver B (Spec (.of k)) hk) (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B _ hk).obj T) :
    ∃ g, t ∈ curveNormalizedLocus B hX hk f σ hσ T ((translate B hX hk f g).hom.app (op T) ξ) := by
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ξ
  let π := baseChangeProj B hX hk f T
  let p := π.fiberι t ≫ pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom)
  let K : Type u := ((BigFppfOver.toScheme B _ hk).obj T).residueField t
  let : Field K := inferInstanceAs (Field (((BigFppfOver.toScheme B _ hk).obj T).residueField t))
  let : Algebra k K := residueFieldAlgebra (B.inclusion.map T.hom) t
  obtain ⟨L₀, hL₀, h0, h1⟩ := exists_invertible_baseChangeTwist_finrank_eq_one_of_isSepClosed
    k K (B.inclusion.map f) (π.fiberToSpecResidueField t) p
    (isPullback_fiber (B.inclusion.map f) (IsPullback.of_hasPullback _ _) t)
    ((isProjectiveVariety_iff_isProjective k _).1 inferInstance)
    (rep (DCAG.Picard.schemePullbackClass (π.fiberι t) x))
  let x₀ : picardAt B hX hk f (baseObj B hk) := DCAG.Picard.schemePullbackClass
    (pullback.fst _ _) (DCAG.SheafOfModules.picardClass _ _ L₀ hL₀)
  obtain ⟨hM, hcls⟩ := exists_picardClass_baseChangeTwist_eq p _ L₀ hL₀
  have hx₀ : DCAG.Picard.schemePullbackClass (π.fiberι t)
      (picardMap B hX hk f (toBaseObj B hk T) x₀ + x) =
        DCAG.SheafOfModules.picardClass _ _ _ hM := by
    rw [hcls, DCAG.Picard.schemePullbackClass_add, add_comm, DCAG.Picard.schemePullbackClass_comp,
      DCAG.Picard.schemePullbackClass_comp, Category.assoc, baseChangeMap_comp_fst]
  have hrank (n : ℕ) := (fibreRank_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T
      (picardMap B hX hk f (toBaseObj B hk T) x₀ + x) t n).trans <|
    (classFibreRank_eq_fibre π _ t n).trans <| (congrArg (fun y ↦ Module.finrank _
      (cohomologyOverField _ (π.fiberToSpecResidueField t) (rep y) n)) hx₀).trans
      (DCAG.FibreCohomology.cohomologyOverFieldMapIso _ _ (nonempty_rep_picardClass_iso _ hM).some
        n).toLinearEquiv.finrank_eq
  refine ⟨toPicardFunctorHom B hX hk f (baseObj B hk) x₀, ?_⟩
  rw [translate_toPicardFunctorHom, mem_curveNormalizedLocus_iff, hrank, hrank]
  exact ⟨h1, h0⟩

end DCAG.PicardFunctor
