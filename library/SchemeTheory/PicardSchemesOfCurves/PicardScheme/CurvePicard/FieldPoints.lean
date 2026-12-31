/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/FieldPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicardBasePoints
public import SchemeTheory.Varieties.PicardScheme.CurvePicard.FibreDegreeAdd

/-!
# The Picard functor of a curve over a field extension

Let $X$ be a scheme over a field $k$ with a rational point, such that
$\mathcal{O}_T \to f_{T,*}\mathcal{O}_{X_T}$ is an isomorphism for all test schemes $T$. If
$\operatorname{Pic}(T) = 0$, for instance if $T$ is the spectrum of a field, then
$\operatorname{Pic}(X_T) \to \operatorname{Pic}_{X/k}(T)$ is an isomorphism. For a curve $X$ and
$T = \operatorname{Spec} K$ the degree on the fibre of an element of $\operatorname{Pic}_{X/k}(T)$
is the degree of the corresponding class on the curve $X_K$.

## Main definitions

* `DCAG.PicardFunctor.picardAddEquivOfSubsingleton`: the isomorphism
  $\operatorname{Pic}(X_T) \cong \operatorname{Pic}_{X/k}(T)$.
* `DCAG.PicardFunctor.fieldObj`, `DCAG.PicardFunctor.fieldCurve`: the test scheme
  $\operatorname{Spec} K$ and the curve $X_K$.

## Main results

* `DCAG.PicardFunctor.fibreDegree_fieldObj`: the comparison of the degrees.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
    IsIso (baseChangeProj B hX hk f U).toLRSHom.toHom.c)
  (T : BigFppfOver B (Spec (.of k)) hk)
  [Subsingleton (DCAG.Picard.ofScheme ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T))]

include σ hσ hOiso in
/-- If `Pic(T) = 0`, then `Pic(X_T) → Pic_{X/k}(T)` is bijective. -/
theorem bijective_toPicardFunctorHom_of_subsingleton :
    Function.Bijective (toPicardFunctorHom B hX hk f T) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T⟩
  obtain ⟨y, rfl⟩ := (exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom
    B hX hk f σ hσ hOiso T x).1 hx
  rw [Subsingleton.elim y 0]
  exact map_zero (DCAG.Picard.schemePullbackClassHom (baseChangeProj B hX hk f T))

include σ hσ hOiso in
/-- **The isomorphism `Pic(X_T) ≅ Pic_{X/k}(T)`** for a test scheme `T` with `Pic(T) = 0`. -/
def picardAddEquivOfSubsingleton :
    picardAt B hX hk f T ≃+ (picardFunctor B hX hk f).obj (op T) :=
  AddEquiv.ofBijective (toPicardFunctorHom B hX hk f T)
    (bijective_toPicardFunctorHom_of_subsingleton B hX hk f σ hσ hOiso T)

/-! ### Points over a field -/

section Field

omit [Subsingleton (DCAG.Picard.ofScheme ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T))]

variable [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  (K : Type u) [Field K] [Algebra k K] (hK : B.Contains (Spec (.of K)))

/-- The test scheme `Spec K` for a field extension `K` of `k`. It is an abbreviation, so that its
structure morphism is seen to be `Spec K ⟶ Spec k`. -/
abbrev fieldObj : BigFppfOver B (Spec (.of k)) hk :=
  Over.mk (ObjectProperty.homMk (X := B.obj hK) (Y := B.obj hk)
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- The base change `X_K ⟶ Spec K`. It is an abbreviation, so that the results on `baseChangeProj`
apply. -/
abbrev fieldCurve : baseChange B hX hk f (fieldObj B hk K hK) ⟶ Spec (.of K) :=
  baseChangeProj B hX hk f (fieldObj B hk K hK)

omit [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)] in
/-- `X_K` is the pullback of `X ⟶ Spec k` along `Spec K ⟶ Spec k`. -/
theorem isPullback_fieldCurve : IsPullback
    (pullback.fst (B.inclusion.map f) (B.inclusion.map (fieldObj B hk K hK).hom))
    (fieldCurve B hX hk f K hK) (B.inclusion.map f)
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  IsPullback.of_hasPullback _ _

omit [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] in
/-- `X_K` is proper over `K` if `X` is proper over `k`. -/
instance isProper_fieldCurve : IsProper (fieldCurve B hX hk f K hK) :=
  MorphismProperty.of_isPullback (isPullback_fieldCurve B hX hk f K hK) inferInstance

omit [IsProper (B.inclusion.map f)] in
/-- `X_K` is a curve over `K`. -/
instance isCurve_fieldCurve : IsCurve K (fieldCurve B hX hk f K hK) :=
  isCurve_of_isPullback _ _ _ (isPullback_fieldCurve B hX hk f K hK)

omit [IsProper (B.inclusion.map f)] in
/-- The topological Krull dimension of `X_K` is at most `1`. -/
theorem topologicalKrullDim_fieldCurve_le :
    topologicalKrullDim (baseChange B hX hk f (fieldObj B hk K hK)) ≤ 1 :=
  (IsCurve.topologicalKrullDim_eq_one (fieldCurve B hX hk f K hK)).le

/-- **The degree on the fibre over the point of `Spec K` of an element of `Pic_{X/k}(Spec K)` is the
degree of the corresponding Picard class on the curve `X_K` over `K`.** -/
theorem fibreDegree_fieldObj (x : picardAt B hX hk f (fieldObj B hk K hK))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj (fieldObj B hk K hK)) :
    fibreDegree B hX hk f σ hσ hOiso (fieldObj B hk K hK)
        (toPicardFunctorHom B hX hk f (fieldObj B hk K hK) x) t =
      picardDegree K (fieldCurve B hX hk f K hK) (topologicalKrullDim_fieldCurve_le B hX hk f K hK)
        (DCAG.GluePicard.picardModelAddEquiv
          (baseChange B hX hk f (fieldObj B hk K hK)).toRingedSpace x) := by
  have he (y : picardAt B hX hk f (fieldObj B hk K hK)) :
      fibreEuler B hX hk f σ hσ hOiso (fieldObj B hk K hK)
        (toPicardFunctorHom B hX hk f (fieldObj B hk K hK) y) t =
      DCAG.PicardCurve.classEuler (fieldCurve B hX hk f K hK) y := by
    rw [fibreEuler, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom]
    exact congrArg₂ (fun a b : ℕ ↦ (a : ℤ) - b)
      (DCAG.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology _ _ t 0).symm
      (DCAG.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology _ _ t 1).symm
  have hd := DCAG.PicardCurve.classEuler_sub_eq_picardDegree (fieldCurve B hX hk f K hK)
    (topologicalKrullDim_fieldCurve_le B hX hk f K hK)
  have h₀ := hd 0
  rw [map_zero, map_zero] at h₀
  rw [fibreDegree, ← map_zero (toPicardFunctorHom B hX hk f (fieldObj B hk K hK)), he, he, ← hd x,
    ← sub_eq_zero.1 h₀]

end Field

end DCAG.PicardFunctor

end
