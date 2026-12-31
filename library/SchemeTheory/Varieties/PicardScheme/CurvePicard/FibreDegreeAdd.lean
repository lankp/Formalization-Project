/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/FibreDegreeAdd.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.RiemannRochEffective
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
public import SchemeTheory.EtaleCohomology.CohomologyOfAPoint
public import SchemeTheory.LimitsOfSchemes.TwoAffineCech.OverScheme
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.Basic
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.FibreEuler
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.DegreeComponent
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.SectionDivisor
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicardBasePoints
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# The fiber degree of points of the Picard functor of a curve is additive

On a proper curve `Z` over a field `K` the Euler characteristic `χ(Z, L)` of an invertible module
differs from `χ(Z, 𝒪_Z)` by the degree of `L`, which is additive on `Pic(Z)` ([Stacks, Tag 0AYX]).
The fibers `X_t` of `X_T ⟶ T` are base changes of a smooth proper curve `X` to the residue fields
of `T`. Hence the fiber degree `deg(L_t) = χ(X_t, L_t) - χ(X_t, 𝒪)` of a point of the Picard functor
is additive, and `χ(X_t, 𝒪) = 1 - g`, where `g` is the genus of `X`.

## Main definitions

* `DCAG.PicardCurve.classEuler`: the Euler characteristic of a Picard class.

## Main results

* `DCAG.PicardCurve.classEuler_sub_eq_picardDegree`: `χ(y) - χ(𝒪_Z) = deg y`.
* `DCAG.PicardCurve.classEuler_add`: `χ(y₁ + y₂) + χ(0) = χ(y₁) + χ(y₂)` on a proper curve.
* `DCAG.PicardFunctor.fibreEuler_toPicardFunctorHom`: the fiber Euler characteristic of a class is
  the Euler characteristic of its pullback to the fiber.
* `DCAG.PicardFunctor.isCurve_fibreAtProj`: the fibers of `X_T ⟶ T` are proper curves.
* `DCAG.PicardFunctor.fibreDegree_add`: the fiber degree is additive.
* `DCAG.PicardFunctor.fibreEuler_zero`: the fiber Euler characteristic of the zero point is `1 - g`.
* `DCAG.PicardFunctor.isDegreeComponent_degreeSubfunctor`: the subfunctor of points of degree `d` is
  the degree-`d` component of the Picard functor.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.PicardCurve

variable {K : Type u} [Field K] {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of K))

/-- The Euler characteristic `dim_K H⁰(Z, L) - dim_K H¹(Z, L)` of a Picard class of a scheme `Z`
over a field `K`, where `L` is the chosen representative of the class. -/
def classEuler (y : DCAG.Picard.ofScheme Z) : ℤ :=
  (Module.finrank K (cohomologyOverField K fZ (rep y) 0) : ℤ) -
    Module.finrank K (cohomologyOverField K fZ (rep y) 1)

variable [IsProper fZ] (hdim : topologicalKrullDim Z ≤ 1)

include hdim in
/-- On a scheme `Z` of dimension at most one, proper over a field, the Euler characteristic of a
Picard class exceeds that of the structure sheaf by the degree of the class. -/
theorem classEuler_sub_eq_picardDegree (y : DCAG.Picard.ofScheme Z) :
    classEuler fZ y - ((Module.finrank K (cohomologyOverField K fZ
        (SheafOfModules.unit Z.ringCatSheaf) 0) : ℤ) -
      Module.finrank K (cohomologyOverField K fZ (SheafOfModules.unit Z.ringCatSheaf) 1)) =
      picardDegree K fZ hdim (DCAG.GluePicard.picardModelAddEquiv Z.toRingedSpace y) := by
  have hS : DCAG.SheafOfModules.IsInvertible Z.presheaf (Scheme.ringCatIsSheaf Z) (rep y) :=
    (DCAG.Picard.picardRepresentative Z.toRingedSpace y).property
  have hy : DCAG.GluePicard.picardModelAddEquiv Z.toRingedSpace y =
      schemePicardClassOf Z (rep y) hS :=
    (congrArg (DCAG.GluePicard.picardModelAddEquiv Z.toRingedSpace)
      (DCAG.Picard.classOf_picardRepresentative Z.toRingedSpace y)).symm.trans
      (DCAG.GluePicard.picardModelAddEquiv_classOf _ _ hS)
  rw [hy, picardDegree_classOf]
  let := isInvertible_of_stacks_isInvertible Z (rep y) hS
  exact (invertibleCurveDegree_eq_finrank_sub K fZ hdim (rep y)).symm

include hdim in
/-- On a scheme `Z` of dimension at most one, proper over a field, the Euler characteristic of
Picard classes satisfies `χ(y₁ + y₂) + χ(0) = χ(y₁) + χ(y₂)`. -/
theorem classEuler_add (y₁ y₂ : DCAG.Picard.ofScheme Z) :
    classEuler fZ (y₁ + y₂) + classEuler fZ 0 = classEuler fZ y₁ + classEuler fZ y₂ := by
  have h := classEuler_sub_eq_picardDegree fZ hdim
  have h12 := (h (y₁ + y₂)).trans ((congrArg (picardDegree K fZ hdim) (map_add _ y₁ y₂)).trans
    (map_add (picardDegree K fZ hdim) _ _))
  have h0 := (h 0).trans ((congrArg (picardDegree K fZ hdim) (map_zero _)).trans
    (map_zero (picardDegree K fZ hdim)))
  linarith [h y₁, h y₂]

end DCAG.PicardCurve

namespace DCAG.PicardFunctor

open DCAG.PicardCurve DCAG.FibreCohomology

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
    IsIso (baseChangeProj B hX hk f U).toLRSHom.toHom.c)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]

omit [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)] in
/-- Let `x` be a Picard class of `X_T`. The fiber Euler characteristic at `t ∈ T` of its image in
the Picard functor is the Euler characteristic of the pullback of `x` to the fiber `X_t`. -/
theorem fibreEuler_toPicardFunctorHom (T : BigFppfOver B (Spec (.of k)) hk)
    (x : picardAt B hX hk f T) (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    fibreEuler B hX hk f σ hσ hOiso T (toPicardFunctorHom B hX hk f T x) t =
      classEuler (fibreAtProj (baseChangeProj B hX hk f T) t)
        (DCAG.Picard.schemePullbackClass (fibreAtMap (baseChangeProj B hX hk f T) t) x) := by
  rw [fibreEuler, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom,
    classFibreRank_eq_fibre, classFibreRank_eq_fibre]
  rfl

/-- The fiber of `X_T ⟶ T` over a point `t` is a proper curve over the residue field `κ(t)`, for a
smooth, proper and geometrically irreducible curve `X` over `k`. -/
theorem isCurve_fibreAtProj (T : BigFppfOver B (Spec (.of k)) hk)
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    IsProper (fibreAtProj (baseChangeProj B hX hk f T) t) ∧
      IsCurve (((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T).residueField t)
        (fibreAtProj (baseChangeProj B hX hk f T) t) := by
  let : Algebra k (((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T).residueField t) :=
    residueFieldAlgebra (B.inclusion.map T.hom) t
  have h := AlgebraicGeometry.isPullback_fiber (B.inclusion.map f)
    (IsPullback.of_hasPullback (B.inclusion.map f) (B.inclusion.map T.hom)) t
  exact ⟨MorphismProperty.of_isPullback h inferInstance, isCurve_of_isPullback _ _ _ h⟩

/-- The fiber degree of points of the Picard functor of a curve is additive: `deg((ξ + η)_t) =
deg(ξ_t) + deg(η_t)` for all `t ∈ T`. -/
theorem fibreDegree_add (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ η : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    fibreDegree B hX hk f σ hσ hOiso T (ξ + η) t =
      fibreDegree B hX hk f σ hσ hOiso T ξ t + fibreDegree B hX hk f σ hσ hOiso T η t := by
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T ξ
  obtain ⟨y, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T η
  obtain ⟨hP, hC⟩ := isCurve_fibreAtProj B hX hk f T t
  have := hP
  have := hC
  have hdim : topologicalKrullDim (fibreAt (baseChangeProj B hX hk f T) t) ≤ 1 :=
    hC.topologicalKrullDim_eq_one.le
  have h := @classEuler_add _ _ _ (fibreAtProj (baseChangeProj B hX hk f T) t) hP hdim
    (DCAG.Picard.schemePullbackClass (fibreAtMap (baseChangeProj B hX hk f T) t) x)
    (DCAG.Picard.schemePullbackClass (fibreAtMap (baseChangeProj B hX hk f T) t) y)
  have hpb0 : DCAG.Picard.schemePullbackClass (fibreAtMap (baseChangeProj B hX hk f T) t)
      (0 : picardAt B hX hk f T) = 0 :=
    map_zero (DCAG.Picard.schemePullbackClassHom _)
  simp only [fibreDegree]
  rw [← map_add, ← (toPicardFunctorHom B hX hk f T).map_zero, fibreEuler_toPicardFunctorHom,
    fibreEuler_toPicardFunctorHom, fibreEuler_toPicardFunctorHom, fibreEuler_toPicardFunctorHom,
    DCAG.Picard.schemePullbackClass_add, hpb0]
  linarith

/-- The pullback of the zero Picard class along a morphism of schemes is zero. -/
theorem schemePullbackClass_zero {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    DCAG.Picard.schemePullbackClass g (0 : DCAG.Picard.ofScheme Y) = 0 :=
  map_zero (DCAG.Picard.schemePullbackClassHom g)

/-- The fiber Euler characteristic of the zero point of the Picard functor is `1 - g`, where `g` is
the genus of the curve `X`: on each fiber, `χ(X_t, 𝒪) = 1 - g`. -/
theorem fibreEuler_zero (T : BigFppfOver B (Spec (.of k)) hk)
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    fibreEuler B hX hk f σ hσ hOiso T 0 t = 1 - genus (B.inclusion.map f) := by
  obtain ⟨hP, hC⟩ := isCurve_fibreAtProj B hX hk f T t
  have hdim : topologicalKrullDim (fibreAt (baseChangeProj B hX hk f T) t) ≤ 1 :=
    hC.topologicalKrullDim_eq_one.le
  let := residueFieldAlgebra (B.inclusion.map T.hom) t
  have hZ := AlgebraicGeometry.isPullback_fiber (B.inclusion.map f)
    (IsPullback.of_hasPullback (B.inclusion.map f) (B.inclusion.map T.hom)) t
  have hiso := AlgebraicGeometry.isIso_globalSections_of_isPullback
    (K := (B.inclusion.obj T.left).residueField t) _ _ _ hZ
  have h := @classEuler_sub_eq_picardDegree _ _ _ (fibreAtProj (baseChangeProj B hX hk f T) t)
    hP hdim 0
  rw [map_zero, map_zero] at h
  have h1 := @genus_eq_finrank_cohomologyOverField_unit_one' _ _ _
    (fibreAtProj (baseChangeProj B hX hk f T) t)
  have h2 : genus (fibreAtProj (baseChangeProj B hX hk f T) t) = genus (B.inclusion.map f) :=
    genus_baseChange k ((B.inclusion.obj T.left).residueField t) _ _ _ hZ
  have h0 := @finrank_cohomologyOverField_unit_zero_eq_one _ _ _
    (fibreAtProj (baseChangeProj B hX hk f T) t) hiso
  rw [← (toPicardFunctorHom B hX hk f T).map_zero, fibreEuler_toPicardFunctorHom,
    schemePullbackClass_zero]
  linarith

/-- The subfunctor of points of fiber degree `d` is the degree-`d` component of the Picard functor:
the class of an invertible module lies in it if and only if the Euler characteristic on every fiber
is `d + 1 - g`. -/
theorem isDegreeComponent_degreeSubfunctor (d : ℤ) :
    DCAG.AbelMap.IsDegreeComponent B hX hk f d (degreeSubfunctor B hX hk f σ hσ hOiso d) := by
  intro T L hL
  change (∀ t, fibreDegree B hX hk f σ hσ hOiso T _ t = d) ↔ _
  refine forall_congr' fun t ↦ ?_
  rw [fibreDegree, fibreEuler_zero]
  have he : fibreEuler B hX hk f σ hσ hOiso T ((toPicardFunctor B hX hk f).app (op T)
      (DCAG.SheafOfModules.picardClass _ _ L hL)) t =
      (Module.finrank ((B.inclusion.obj T.left).residueField t)
        (fibreCohomology (pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)) L t 0) : ℤ) -
      Module.finrank ((B.inclusion.obj T.left).residueField t)
        (fibreCohomology (pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)) L t 1) := by
    change fibreEuler B hX hk f σ hσ hOiso T (toPicardFunctorHom B hX hk f T
      (DCAG.SheafOfModules.picardClass _ _ L hL)) t = _
    rw [fibreEuler, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom,
      classFibreRank_picardClass, classFibreRank_picardClass]
    rfl
  rw [he]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end DCAG.PicardFunctor
