/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/DegreeComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.TwoAffineCover
import SchemeTheory.LimitsOfSchemes.TwoAffineCech.OverScheme

/-!
# The degree of the points of the Picard functor of a curve on the fibres

Let $X$ be a proper scheme over a field $k$ with a rational point, covered by two affine opens, for
instance a curve, and suppose $\mathcal{O}_T \cong f_{T,*}\mathcal{O}_{X_T}$ for every test
scheme $T$. For an element of $\operatorname{Pic}_{X/k}(T)$, the class of an invertible module
$\mathcal{L}$ on $X_T$, the *fibre degree*
$$\deg(\mathcal{L}_t) = \chi(X_t, \mathcal{L}_t) - \chi(X_t, \mathcal{O}_{X_t})$$
is a locally constant function of $t \in T$ that is compatible with base change. So the elements of
fibre degree $d$ form a subfunctor.

## Main definitions

* `DCAG.PicardFunctor.fibreEuler`: the Euler characteristic on the fibres.
* `DCAG.PicardFunctor.fibreDegree`: the degree on the fibres.
* `DCAG.PicardFunctor.degreeSubfunctor`: the subfunctor of the elements of degree $d$.

## Main results

* `DCAG.PicardFunctor.isLocallyConstant_fibreDegree`: the fibre degree is locally constant.
* `DCAG.PicardFunctor.fibreDegree_map`: it is compatible with base change.

## References

* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.FibreCohomology DCAG.PicardCurve

universe u

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS) in
/-- The restriction maps of the Picard functor send zero to zero. -/
theorem picardFunctor_map_zero {T T' : BigFppfOver B S hS} (g : T' ⟶ T) :
    (picardFunctor B hX hS f).map g.op 0 = 0 := by
  rw [← map_zero (toPicardFunctorHom B hX hS f T), map_toPicardFunctorHom, map_zero, map_zero]

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
    IsIso (baseChangeProj B hX hk f U).toLRSHom.toHom.c)

/-- The *Euler characteristic* `dim H⁰(X_t, L_t) - dim H¹(X_t, L_t)` of an element of the Picard
functor of a curve on the fibre over `t`, where `L` is an invertible module with this class. -/
def fibreEuler (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) : ℤ :=
  (fibreRank B hX hk f σ hσ hOiso T ξ t 0 : ℤ) - fibreRank B hX hk f σ hσ hOiso T ξ t 1

/-- The *degree* `χ(X_t, L_t) - χ(X_t, 𝒪)` of an element of the Picard functor of a curve on the
fibre over `t`, where `L` is an invertible module with this class. -/
def fibreDegree (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) : ℤ :=
  fibreEuler B hX hk f σ hσ hOiso T ξ t - fibreEuler B hX hk f σ hσ hOiso T 0 t

variable [IsProper (B.inclusion.map f)]

section Cover

variable (U : DCAG.TwoAffineCech.Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
  (hUaff : ∀ i, IsAffineOpen (U i))

include hU hUaff

/-- **The Euler characteristic on the fibres is locally constant**, if `X` is covered by two affine
opens. -/
theorem isLocallyConstant_fibreEuler (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    IsLocallyConstant (fibreEuler B hX hk f σ hσ hOiso T ξ) := by
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T ξ
  have he : fibreEuler B hX hk f σ hσ hOiso T (toPicardFunctorHom B hX hk f T x) = fun t ↦
      (classFibreRank (baseChangeProj B hX hk f T) x t 0 : ℤ) -
        classFibreRank (baseChangeProj B hX hk f T) x t 1 := by
    funext t
    rw [fibreEuler, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom]
  rw [he]
  exact DCAG.TwoAffineCech.isLocallyConstant_fibreEuler_of_isPullback
    (B.inclusion.map f) U hU hUaff (B.inclusion.map T.hom) _ _
    (IsPullback.of_hasPullback (B.inclusion.map f) (B.inclusion.map T.hom)) (rep x)

/-- **The degree on the fibres is locally constant**, if `X` is covered by two affine opens. -/
theorem isLocallyConstant_fibreDegree (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    IsLocallyConstant (fibreDegree B hX hk f σ hσ hOiso T ξ) :=
  (isLocallyConstant_fibreEuler B hX hk f σ hσ hOiso U hU hUaff T ξ).sub
    (isLocallyConstant_fibreEuler B hX hk f σ hσ hOiso U hU hUaff T 0)

end Cover

/-- **The degree on the fibres is compatible with base change.** -/
theorem fibreDegree_map {T T' : BigFppfOver B (Spec (.of k)) hk} (g : T' ⟶ T)
    (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T') :
    fibreDegree B hX hk f σ hσ hOiso T' ((picardFunctor B hX hk f).map g.op ξ) t =
      fibreDegree B hX hk f σ hσ hOiso T ξ (B.inclusion.map g.left t) := by
  rw [fibreDegree, ← picardFunctor_map_zero B hX hk f g]
  simp only [fibreDegree, fibreEuler, fibreRank_map]

/-- The subfunctor of the Picard functor of a curve whose elements have degree `d` on every
fibre. -/
def degreeSubfunctor (d : ℤ) : Subfunctor (picardFunctor B hX hk f) where
  obj T := {ξ | ∀ t, fibreDegree B hX hk f σ hσ hOiso T.unop ξ t = d}
  map g _ hξ t := (fibreDegree_map B hX hk f σ hσ hOiso g.unop _ t).trans (hξ _)

end DCAG.PicardFunctor

end
