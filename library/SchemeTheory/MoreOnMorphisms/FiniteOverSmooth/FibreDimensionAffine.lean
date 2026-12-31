/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FibreDimensionAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissageSpecTransport

/-!
# The local dimension of a fibre on an affine chart

Let `f : X ⟶ S` be a morphism of schemes, let `x` be a point of `X`, and let `U ⊆ S` and `V ⊆ X` be
affine opens with `x ∈ V` and `f(V) ⊆ U`. The local dimension at `x` of the fibre through `x` is the
relative dimension of `Γ(S, U) ⟶ Γ(X, V)` at the prime ideal of `x`.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt`

## References

* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
* [Stacks Project, Definition 10.125.1 (Tag 00QD)](https://stacks.math.columbia.edu/tag/00QD)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- In the affine open `V` the points of the fibre of `f` through `x` are the primes over the prime
of `f x`. -/
private theorem apply_eq_iff_comap_primeIdealOf {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hxV : x ∈ V) (v : V) :
    f v = f x ↔ PrimeSpectrum.comap (f.appLE U V hVU).hom (hV.primeIdealOf v) =
      hU.primeIdealOf ⟨f x, hVU hxV⟩ := by
  rw [IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU v.2 (f := f)]
  refine ⟨fun h ↦ congrArg hU.primeIdealOf (Subtype.ext h), fun h ↦ ?_⟩
  have h2 := congrArg hU.fromSpec h
  rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h2

/-- For affine opens `U ⊆ S` and `V ⊆ X` with `x ∈ V` and `V ⊆ f⁻¹(U)`, the local dimension of the
fibre of `f` through `x` equals the relative dimension of `Γ(S, U) → Γ(X, V)` at the prime
corresponding to `x`. -/
theorem topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt
    {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      Algebra.relativeDimensionAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  let _inst := (f.appLE U V hVU).hom.toAlgebra
  let e := Scheme.homeoOfIso hV.isoSpec
  have heq : ∀ v : ↥V, e v = hV.primeIdealOf v := fun v ↦ rfl
  have hopen : Topology.IsOpenEmbedding (Subtype.val ∘ (e.symm : _ → ↥V)) :=
    (V.2.isOpenEmbedding_subtypeVal).comp e.symm.isOpenEmbedding
  have hpre : (Subtype.val ∘ (e.symm : _ → ↥V)) ⁻¹' ((f : X → S) ⁻¹' {f x}) =
      PrimeSpectrum.comap (f.appLE U V hVU).hom ⁻¹' {hU.primeIdealOf ⟨f x, hVU hxV⟩} := by
    ext t
    have hid : hV.primeIdealOf (e.symm t) = t :=
      (heq (e.symm t)).symm.trans (e.apply_symm_apply t)
    refine (apply_eq_iff_comap_primeIdealOf f hU hV hVU hxV (e.symm t)).trans ?_
    rw [hid]
    exact Set.mem_singleton_iff.symm
  have hesym : e.symm (hV.primeIdealOf ⟨x, hxV⟩) = ⟨x, hxV⟩ :=
    e.symm_apply_eq.mpr (heq ⟨x, hxV⟩).symm
  have hmemq : hV.primeIdealOf ⟨x, hxV⟩ ∈
      (Subtype.val ∘ (e.symm : _ → ↥V)) ⁻¹' ((f : X → S) ⁻¹' {f x}) :=
    congrArg (fun v : V ↦ f v) hesym
  have key := (hopen.restrictPreimage ((f : X → S) ⁻¹' {f x})).topologicalKrullDimAt_eq
    ⟨hV.primeIdealOf ⟨x, hxV⟩, hmemq⟩
  have hval : (((f : X → S) ⁻¹' {f x}).restrictPreimage
        (Subtype.val ∘ (e.symm : _ → ↥V))) ⟨hV.primeIdealOf ⟨x, hxV⟩, hmemq⟩ =
      (⟨x, rfl⟩ : ↥((f : X → S) ⁻¹' {f x})) :=
    Subtype.ext (congrArg (fun v : V ↦ (v : X)) hesym)
  rw [topologicalKrullDimAt_fiber_asFiber_eq_preimage f x, (congrArg _ hval).symm.trans key,
    Algebra.relativeDimensionAt]
  refine topologicalKrullDimAt_congr_set ?_ _ _ _
  exact hpre.trans <| congrArg _ <| Set.singleton_eq_singleton_iff.mpr
    (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV (f := f)).symm

/-- The form in which `topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt` is used: a
numerical value of the local fibre dimension of `f` at `x` is also the relative dimension of the
ring map on sections over an affine chart around `x`. -/
theorem relativeDimensionAt_appLE_eq_of_fiber_dim
    {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V)
    {d : WithBot ℕ∞} (hd : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = d) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    Algebra.relativeDimensionAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal = d :=
  (topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt f hU hV hVU hxV).symm.trans hd

end AlgebraicGeometry
