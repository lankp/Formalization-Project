/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import Preliminaries.Topology.ConnectedIrreducibleComponent
public import SchemeTheory.Varieties.CurveThroughClosedPoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.DegreeOnFibres
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusIso

/-!
# Points on which every curve has nonzero degree

Let $Y_1$ be a proper variety over an algebraically closed field, $E$ the kernel of an equivalence
and $y$ a closed point at which $Y_1$ is Gorenstein.  If $\omega_{Y_1}$ has nonzero degree on every
curve through $y$ in the Gorenstein locus, then $y$ lies in the locus $U_1$ of the points over which
$\operatorname{Supp}(E)$ has finite fibre.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A21, 0AYR.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.Duality hiding derivedPullback
open AlgebraicGeometry.Scheme.Modules
open DCAG.CompleteIntersection

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace DCAG.FieldKernels.IsPartnerKernel

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

/-- Let $y'$ be a closed point of $Y_2$ at which $Y_2$ is Gorenstein and let $y$ be a closed point
of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$.  If $\omega_{Y_1}$ has nonzero degree on every
curve through $y$ in the Gorenstein locus of $Y_1$, then
$(\iota_{y'}')^{-1}(\operatorname{Supp}(E)) = \{y\}$. -/
theorem preimage_fibreInclusionSnd_eq_singleton [IsIntegral Y₁] {y : Y₁}
    (hy : IsClosed ({y} : Set Y₁)) {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
    (hG : have := isNoetherian_of_locallyOfFiniteType f₂
      Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))
    (hv : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E)
    (h : have := isNoetherian_of_locallyOfFiniteType f₁
      ∀ (C : Scheme.{u}) (i : C ⟶ Y₁) [IsClosedImmersion i] [IsCurve k (i ≫ f₁)],
      y ∈ Set.range i → (∀ c, Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (i c))) →
      ∀ (N : C.Modules)
        [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N],
      Nonempty ((derivedPullback i).obj
          ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) →
      invertibleCurveDegree k (i ≫ f₁)
        (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N ≠ 0) :
    fibreInclusionSnd f₁ f₂ hy' ⁻¹' derivedSupp E = {y} := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  refine TopologicalSpace.NoetherianSpace.eq_singleton_of_forall_isIrreducible_eq_singleton
    (hE.isConnected_preimage_fibreInclusionSnd hy').isPreconnected
    ((isClosed_derivedSupp hE.mem_boundedCoherentDerived).preimage
      (fibreInclusionSnd f₁ f₂ hy').continuous) hv fun S hST hS hSc hyS ↦ ?_
  by_contra hne
  obtain ⟨C, i, hi, hC, hyC, hCS⟩ := exists_isCurve_range_subset f₁ hS hSc hy hyS hne
  have hCE : ∀ c, fibreInclusionSnd f₁ f₂ hy' (i c) ∈ derivedSupp E :=
    fun c ↦ hST (hCS (Set.mem_range_self c))
  have hCG := fun c ↦ hE.isGorensteinLocalRing_stalk_of_mem_fibre hy' hG (hCE c)
  obtain ⟨N, hN, e⟩ := exists_isInvertible_dualizingSheaf_iso_of_isGorenstein f₁ i hCG
  exact h C i hyC hCG N e
    (hE.invertibleCurveDegree_dualizingSheaf_eq_zero hy' hG i hCE N e.some)

/-- **Proposition 3.20** (`prop:curves`).

Source statement: "Assume Setup 3.1 where $k$ is algebraically closed and $Y_1$ is a variety. Let
$y$ be a closed point of the Gorenstein locus of $Y_1$ such that $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has nonzero degree for every curve $C$ in $Y_1$ which contains $y$ and is contained
in the Gorenstein locus of $Y_1$. Then $y$ lies in the open subset $U_1$ of Proposition 3.15."

**Points on which every curve has nonzero degree.**  Let $Y_1$ be a variety and $y$ a closed
point of its Gorenstein locus such that $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ has nonzero degree for
every curve $C$ in $Y_1$ which contains $y$ and is contained in the Gorenstein locus.  Then $y$ lies
in $U_1$.  The pullback $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ is an invertible sheaf $N$ in degree
zero by `exists_isInvertible_dualizingSheaf_iso_of_isGorenstein`, and the hypothesis is on the
degree of $N$. -/
@[paper Lan26n "prop:curves"]
theorem mem_pointLocusFst_of_forall_degree_ne_zero [IsIntegral Y₁] {y : Y₁}
    (hy : IsClosed ({y} : Set Y₁)) (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y))
    (h : have := isNoetherian_of_locallyOfFiniteType f₁
      ∀ (C : Scheme.{u}) (i : C ⟶ Y₁) [IsClosedImmersion i] [IsCurve k (i ≫ f₁)],
      y ∈ Set.range i → (∀ c, Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (i c))) →
      ∀ (N : C.Modules)
        [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N],
      Nonempty ((derivedPullback i).obj
          ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) →
      invertibleCurveDegree k (i ≫ f₁)
        (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N ≠ 0) :
    y ∈ hE.pointLocusFst := by
  obtain ⟨v, hv, hvc, rfl⟩ := hE.exists_mem_derivedSupp_fst_eq hy
  have hG₂ := (hE.isGorensteinLocalRing_iff_of_mem_derivedSupp hv).1 hG
  have hy' : IsClosed ({pullback.snd f₁ f₂ v} : Set Y₂) := by
    simpa using (pullback.snd f₁ f₂).isClosedMap _ hvc
  obtain ⟨z, hz⟩ : v ∈ Set.range (fibreInclusionSnd f₁ f₂ hy') :=
    range_fibreInclusionSnd f₁ f₂ hy' ▸ rfl
  have hz₁ : pullback.fst f₁ f₂ v = z :=
    hz ▸ (fst_snd_fibreInclusionSnd_apply f₁ (f₂ := f₂) hy' z).1
  have hT := hE.preimage_fibreInclusionSnd_eq_singleton hy hy' hG₂
    ((congrArg (· ∈ derivedSupp E)
      ((congrArg (fibreInclusionSnd f₁ f₂ hy') hz₁).trans hz)).mpr hv) h
  have hU₂ : pullback.snd f₁ f₂ v ∈ hE.pointLocusSnd := by
    rw [mem_pointLocusSnd, ← range_fibreInclusionSnd f₁ f₂ hy',
      ← Set.image_preimage_eq_inter_range, hT]
    exact (Set.finite_singleton _).image _
  obtain ⟨_, _, _, _, _, _, _, hs, -⟩ := hE.exists_iso_pointLocus
  exact (hs ▸ (⟨hv, hU₂⟩ : v ∈ derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' hE.pointLocusSnd) :
    v ∈ derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst).2

end DCAG.FieldKernels.IsPartnerKernel
