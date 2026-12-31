/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/IntegralClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.IntegralClosure.DedekindDomain
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.DimensionOne.Jacobson

/-!
# Integral closures of one-dimensional semilocal domains

The integral closure of a Noetherian semilocal domain of dimension at most one in its fraction field
is a semilocal Dedekind domain. If `x` lies in its Jacobson radical, then each element of the
integral closure lies in the domain after multiplication by a power of `x`.

## Main results

* `IsIntegralClosure.finite_maximalSpectrum`: the integral closure is semilocal.
* `IsIntegralClosure.exists_pow_mul_mem_range`: multiplication by a power of `x` maps a given
  element of the integral closure into the domain.

## References

* [Stacks Project, Tag 09N2](https://stacks.math.columbia.edu/tag/09N2)
-/

@[expose] public section

namespace IsIntegralClosure

/-- A finitely generated submodule over a domain `B` of an algebra contained in the fraction field
of `B` is mapped into `B` by multiplication with a nonzero element. -/
private lemma exists_ne_zero_mul_mem_range {B K C : Type*} [CommRing B] [IsDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K] [CommRing C] [Algebra B C] [Algebra C K]
    [IsScalarTower B C K] (hinj : Function.Injective (algebraMap C K)) (N : Submodule B C)
    (hN : N.FG) :
    ∃ d : B, d ≠ 0 ∧ ∀ c ∈ N, algebraMap B C d * c ∈ (algebraMap B C).range := by
  obtain ⟨d, hd, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B)
    (hN.map (IsScalarTower.toAlgHom B C K).toLinearMap)
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun c hc ↦ ?_⟩
  obtain ⟨b, hb⟩ := h _ (Submodule.mem_map_of_mem hc)
  refine ⟨b, hinj ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hb, map_mul, ← IsScalarTower.algebraMap_apply,
    Algebra.smul_def]
  rfl

add_to_stacks 09N2 "the Dedekind-domain assertion"
  IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite

universe u v w

/-- The integral closure of a semilocal Noetherian domain of dimension at most one in its
fraction field is semilocal. -/
@[stacks 09N2 "the semilocal assertion", ega "0 23.2.6" "K' = K case"]
lemma finite_maximalSpectrum (B : Type u) (K : Type v) (C : Type w)
    [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Ring.DimensionLEOne B] [Finite (MaximalSpectrum B)] [Field K] [Algebra B K]
    [IsFractionRing B K] [CommRing C] [Algebra B C] [Algebra C K] [IsScalarTower B C K]
    [IsIntegralClosure C B K] :
    Finite (MaximalSpectrum C) := by
  classical
  have : IsDomain C := Function.Injective.isDomain (algebraMap C K)
    (IsIntegralClosure.algebraMap_injective C B K)
  have : Algebra.IsIntegral B C := IsIntegralClosure.isIntegral_algebra B K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension B K K C
  have : ∀ m : MaximalSpectrum B, Finite {q : Ideal C // q ∈ m.asIdeal.primesOver C} :=
    fun m ↦ (Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient
      B C K K m.asIdeal).2.1.to_subtype
  let g : MaximalSpectrum C →
      Σ m : MaximalSpectrum B, {q : Ideal C // q ∈ m.asIdeal.primesOver C} := fun n ↦ by
    refine ⟨⟨n.asIdeal.comap (algebraMap B C),
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := B) n.asIdeal⟩, ⟨n.asIdeal, ?_⟩⟩
    simp only [Ideal.primesOver]
    exact ⟨n.isMaximal.isPrime, Ideal.LiesOver.mk rfl⟩
  exact Finite.of_injective g fun _ _ h ↦ MaximalSpectrum.ext (congrArg (fun z ↦ z.2.1) h)

/-- Let `B` be a domain of dimension at most one and `x` an element of the Jacobson radical of its
integral closure. For each element `y` of the integral closure, the product `x ^ n * y` lies in `B`
for some `n`. -/
@[stacks 09N2 "the conductor assertion"]
lemma exists_pow_mul_mem_range (B : Type u) (K : Type v) (C : Type w)
    [CommRing B] [IsDomain B] [Ring.DimensionLEOne B] [Field K] [Algebra B K]
    [IsFractionRing B K] [CommRing C] [Algebra B C] [Algebra C K] [IsScalarTower B C K]
    [IsIntegralClosure C B K]
    (x : C) (hxj : x ∈ Ring.jacobson C) (y : C) :
    ∃ n : ℕ, x ^ n * y ∈ RingHom.range (algebraMap B C) := by
  have hinj : Function.Injective (algebraMap C K) := IsIntegralClosure.algebraMap_injective C B K
  have : IsDomain C := hinj.isDomain (algebraMap C K)
  have : Algebra.IsIntegral B C := IsIntegralClosure.isIntegral_algebra B K
  let A := Algebra.adjoin B ({x, y} : Set C)
  have hA : (Subalgebra.toSubmodule A).FG :=
    fg_adjoin_of_finite (Set.toFinite _) fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have : Algebra.IsIntegral B A :=
    Algebra.IsIntegral.of_injective (IsScalarTower.toAlgHom B A C) Subtype.val_injective
  have : Algebra.IsIntegral A C := Algebra.IsIntegral.tower_top B
  have : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral B A
  obtain ⟨d, hd, hdA⟩ := exists_ne_zero_mul_mem_range (K := K) hinj _ hA
  have hdA0 : algebraMap B A d ≠ 0 := fun h ↦ hd <| IsFractionRing.injective B K <| by
    rw [IsScalarTower.algebraMap_apply B C K, IsScalarTower.algebraMap_apply B A C, h, map_zero,
      map_zero, map_zero]
  let xA : A := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let yA : A := ⟨y, Algebra.subset_adjoin (by simp)⟩
  have hxA : xA ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact Ring.mem_jacobson_of_algebraMap_mem (S := C) Subtype.val_injective
      (by rwa [Ideal.jacobson_bot])
  obtain ⟨n, a, ha⟩ := Ring.exists_dvd_pow_of_mem_jacobson hxA hdA0
  have ha' : x ^ n = algebraMap B C d * a := congrArg Subtype.val ha
  refine ⟨n, ?_⟩
  rw [ha', mul_assoc]
  exact hdA _ (a * yA).2

end IsIntegralClosure
