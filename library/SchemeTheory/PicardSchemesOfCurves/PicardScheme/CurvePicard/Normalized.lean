/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/Normalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Divisors.EffectiveCartier.DimensionDrop
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.EtaleCohomology.CohomologyOfAPoint
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.LimitsOfSchemes.TwoAffineCech.OverScheme
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.DegreeComponent
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Translate
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicardBasePoints
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.Varieties.Smooth.Regular
public import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# The normalized subfunctor of the Picard functor of a curve

Let $X$ be a proper scheme of dimension at most one over a field $k$ with a rational point, such
that $\mathcal{O}_T \to f_{T,*}\mathcal{O}_{X_T}$ is an isomorphism for all test schemes $T$. The
elements $\xi$ of $\operatorname{Pic}_{X/k}(T)$ with $H^1(X_t, \mathcal{L}_t) = 0$ and
$\dim H^0(X_t, \mathcal{L}_t) = 1$ on every fibre form a subfunctor $F$, where $\mathcal{L}$ is an
invertible module with class $\xi$. It is open: the points $t$ with this property form an open
$U \subseteq T$, and the pullback of $\xi$ along $T' \to T$ lies in $F$ if and only if $T' \to T$
factors through $U$. The same holds for the translate $F_g = \{\xi \mid g + \xi \in F\}$ by an
element $g$ of $\operatorname{Pic}_{X/k}(k)$.

## Main definitions

* `DCAG.PicardFunctor.normalizedSubfunctor`: the subfunctor $F$.
* `DCAG.PicardFunctor.normalizedLocus`: the open $U$.
* `DCAG.PicardFunctor.translateSubfunctor`: the translate $F_g$.

## Main results

* `DCAG.PicardFunctor.map_mem_normalizedSubfunctor_iff`: the subfunctor $F$ is open.
* `DCAG.PicardFunctor.map_mem_translateSubfunctor_iff`: the subfunctor $F_g$ is open.

## References

* [Stacks Project, Tag 0B9V](https://stacks.math.columbia.edu/tag/0B9V)
* [Stacks Project, Tag 0B9Q](https://stacks.math.columbia.edu/tag/0B9Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.PicardFunctor

open DCAG.PicardCurve

section Base

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)
  (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)
  (hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)

/-- The *normalized subfunctor* of the Picard functor: the elements with `H¹(X_t, L_t) = 0` and
`dim H⁰(X_t, L_t) = 1` on every fibre, where `L` is an invertible module with this class. -/
def normalizedSubfunctor [IsProper (B.inclusion.map f)] : Subfunctor (picardFunctor B hX hS f) where
  obj T := {ξ | ∀ t, fibreRank B hX hS f σ hσ hOiso T.unop ξ t 1 = 0 ∧
    fibreRank B hX hS f σ hσ hOiso T.unop ξ t 0 = 1}
  map g _ hξ t := by
    rw [← Quiver.Hom.op_unop g, fibreRank_map, fibreRank_map]
    exact hξ _

end Base

section Curve

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  (hOiso : ∀ U : BigFppfOver B (Spec (.of k)) hk,
    IsIso (baseChangeProj B hX hk f U).toLRSHom.toHom.c)
  [IsProper (B.inclusion.map f)] [X.IsSeparated] [IsNoetherian X]
  (hdim : topologicalKrullDim X ≤ 1)

include hdim in
/-- The points `t` of `T` with `H¹(X_t, L_t) = 0` and `dim H⁰(X_t, L_t) = 1` form an open set, where
`L` is an invertible module on `X_T` with class `ξ`. -/
theorem isOpen_normalizedLocus (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    IsOpen {t | fibreRank B hX hk f σ hσ hOiso T ξ t 1 = 0 ∧
      fibreRank B hX hk f σ hσ hOiso T ξ t 0 = 1} := by
  obtain ⟨U, hU, hUaff⟩ := DCAG.TwoAffineCech.exists_cover_isAffineOpen X hdim
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ hOiso T ξ
  simp only [fibreRank_toPicardFunctorHom]
  exact DCAG.TwoAffineCech.isOpen_setOf_fibreCohomology_of_isPullback
    (B.inclusion.map f) U hU hUaff (B.inclusion.map T.hom) _ _
    (IsPullback.of_hasPullback (B.inclusion.map f) (B.inclusion.map T.hom)) (rep x) 1

/-- The open of the points `t` of `T` with `H¹(X_t, L_t) = 0` and `dim H⁰(X_t, L_t) = 1`, where `L`
is an invertible module on `X_T` with class `ξ`. -/
def normalizedLocus (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T).Opens :=
  ⟨_, isOpen_normalizedLocus B hX hk f σ hσ hOiso hdim T ξ⟩

/-- **The normalized subfunctor is open**: the pullback of `ξ` along `h : T' ⟶ T` lies in it if and
only if the image of `h` lies in `normalizedLocus`. -/
theorem map_mem_normalizedSubfunctor_iff {T T' : BigFppfOver B (Spec (.of k)) hk} (h : T' ⟶ T)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    (picardFunctor B hX hk f).map h.op ξ ∈
        (normalizedSubfunctor B hX hk f σ hσ hOiso).obj (op T') ↔
      ∀ t, B.inclusion.map h.left t ∈ normalizedLocus B hX hk f σ hσ hOiso hdim T ξ := by
  exact forall_congr' fun t ↦ and_congr
    (iff_of_eq (congrArg (· = 0) (fibreRank_map B hX hk f σ hσ hOiso h ξ t 1)))
    (iff_of_eq (congrArg (· = 1) (fibreRank_map B hX hk f σ hσ hOiso h ξ t 0)))

/-- The translate `F_g = {ξ | g + ξ ∈ F}` of the normalized subfunctor `F` by an element `g` of the
Picard functor over `k`. It is an abbreviation, so that the results on `Subfunctor.preimage`
apply. -/
abbrev translateSubfunctor (g : (picardFunctor B hX hk f).obj (op (baseObj B hk))) :
    Subfunctor (picardFunctor B hX hk f) :=
  (normalizedSubfunctor B hX hk f σ hσ hOiso).preimage (translate B hX hk f g).hom

/-- **The translates of the normalized subfunctor are open.** -/
theorem map_mem_translateSubfunctor_iff (g : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    {T T' : BigFppfOver B (Spec (.of k)) hk} (h : T' ⟶ T)
    (ξ : (picardFunctor B hX hk f).obj (op T)) :
    (picardFunctor B hX hk f).map h.op ξ ∈
        (translateSubfunctor B hX hk f σ hσ hOiso g).obj (op T') ↔
      ∀ t, B.inclusion.map h.left t ∈ normalizedLocus B hX hk f σ hσ hOiso hdim T
        ((translate B hX hk f g).hom.app (op T) ξ) := by
  rw [← map_mem_normalizedSubfunctor_iff B hX hk f σ hσ hOiso hdim h, translate_hom_app,
    picardFunctor_map_add, map_restrictBase]
  exact Iff.rfl

end Curve

end DCAG.PicardFunctor
