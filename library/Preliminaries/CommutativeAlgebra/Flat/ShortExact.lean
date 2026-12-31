/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.BigOperators
import Preliminaries.Tags.StacksAttribute

/-!
# Intersections of ideal multiples of a flat module

For ideals `I`, `J` of `R` and a flat `R`-module `M` one has `IM ∩ JM = (I ∩ J)M`.

## References

* [Stacks Project, Tag 00HM](https://stacks.math.columbia.edu/tag/00HM)
* [Stacks Project, Tag 00HL](https://stacks.math.columbia.edu/tag/00HL)
-/

@[expose] public section

open TensorProduct

/-- Naturality of `lTensor` and `rTensor`. -/
private lemma tensor_naturality
    {R : Type*} [CommSemiring R]
    {A B P Q : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid P] [AddCommMonoid Q]
    [Module R A] [Module R B] [Module R P] [Module R Q]
    (u : A →ₗ[R] B) (h : P →ₗ[R] Q) (x : A ⊗[R] P) :
    h.lTensor B (u.rTensor P x) = u.rTensor Q (h.lTensor A x) :=
  LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor A u h).trans
    (LinearMap.rTensor_comp_lTensor A u h).symm) x

/-- Part 1: In a short exact sequence `0 → M' → M → M'' → 0` of `R`-modules, if `M'` and `M''` are
flat, then `M` is flat. See also [EGA, III 6.5.10], [EGA, IV 2.1.8], [SGA, 1 IV 1.1],
[EGA, 0 6.4.3]. -/
@[stacks 00HM, ega "0 6.1.2" "M' flat implies M flat"]
theorem flat_of_flat_of_flat
    {R : Type*} [CommRing R]
    {M' M M'' : Type*}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f)
    (hfg : Function.Exact f g)
    (hg : Function.Surjective g)
    [Module.Flat R M'] [Module.Flat R M''] :
    Module.Flat R M := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr ?_
  intro A B _ _ _ _ u hu
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- `(g.lTensor A) x = 0` using flatness of `M''`.
  have hgAx : (g.lTensor A) x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M'') u hu <| by
      rw [map_zero, ← tensor_naturality u g x, hx, map_zero]
  -- Exactness of the `lTensor` sequence lifts `x` to `x' : A ⊗[R] M'`.
  obtain ⟨x', hx'⟩ := (lTensor_exact A hfg hg x).mp hgAx
  -- `(u.rTensor M') x' = 0` via injectivity of `f.lTensor B` (from `M''` flat).
  have hux' : (LinearMap.rTensor M' u) x' = 0 :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg B <| by
      rw [map_zero, tensor_naturality u f x', hx', hx]
  -- Flatness of `M'` gives `x' = 0`, hence `x = 0`.
  have hx'_zero : x' = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M') u hu
      (by rw [hux', map_zero])
  rw [← hx', hx'_zero, map_zero]

/-- Part 2: In a short exact sequence `0 → M' → M → M'' → 0` of `R`-modules, if `M` and `M''` are
flat, then `M'` is flat. See also [EGA, 0 20.6.21], [EGA, IV 2.1.10], [SGA, 4 XVII 4.1.1],
[SGA, 6 I 5.1.1], [EGA, IV 2.1.8], [SGA, 1 IV 1.1]. -/
@[stacks 00HM, ega "0 6.1.2" "M flat implies M' flat"]
theorem flat_of_flat_of_flat_quotient
    {R : Type*} [CommRing R]
    {M' M M'' : Type*}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f)
    (hfg : Function.Exact f g)
    (hg : Function.Surjective g)
    [Module.Flat R M] [Module.Flat R M''] :
    Module.Flat R M' := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr ?_
  intro A B _ _ _ _ u hu
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- `(f.lTensor A) x = 0` via injectivity of `u.rTensor M` (from `M` flat).
  have hfAx : (f.lTensor A) x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M) u hu <| by
      rw [map_zero, ← tensor_naturality u f x, hx, map_zero]
  -- Injectivity of `f.lTensor A` (from `M''` flat) gives `x = 0`.
  exact LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg A
    (by rw [hfAx, map_zero])

/-- If `0 → M'' → M' → M → 0` is a short exact sequence of `R`-modules whose quotient term `M` is
flat, then tensoring with an arbitrary `R`-module `N` leaves the sequence short exact. See also
[EGA, IV 2.1.8], [EGA, 0 15.1.17], [SGA, 3 XV 2.10], [SGA, 4 XVII 4.1.1], [SGA, 1 IV 1.1]. -/
@[stacks 00HL, ega "0 6.1.2" "exact after tensoring"]
theorem flat_tor_zero
    {R : Type*} [CommRing R]
    {M'' M' M N : Type*}
    [AddCommGroup M''] [AddCommGroup M'] [AddCommGroup M] [AddCommGroup N]
    [Module R M''] [Module R M'] [Module R M] [Module R N]
    [Module.Flat R M]
    (f : M'' →ₗ[R] M') (g : M' →ₗ[R] M)
    (hf : Function.Injective f)
    (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Injective (LinearMap.lTensor N f) ∧
    Function.Exact (LinearMap.lTensor N f) (LinearMap.lTensor N g) ∧
    Function.Surjective (LinearMap.lTensor N g) :=
  ⟨LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg N,
    lTensor_exact N hfg hg,
    LinearMap.lTensor_surjective N hg⟩

/-- Let `I` be an ideal of an `R`-algebra `A` with `A/I` flat over `R`. Then `pA ∩ I ⊆ pI` for every
ideal `p` of `R`. -/
theorem Ideal.map_inf_le_map_mul_of_flat {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal R) (I : Ideal A) [Module.Flat R (A ⧸ I)] :
    p.map (algebraMap R A) ⊓ I ≤ p.map (algebraMap R A) * I := by
  rintro z ⟨hz, hzI⟩
  rw [SetLike.mem_coe, Ideal.map, Ideal.span, Submodule.mem_span_set'] at hz
  obtain ⟨n, a, g, rfl⟩ := hz
  choose r hr hrg using fun j ↦ (g j).2
  have hsum : ∑ j, r j • Ideal.Quotient.mk I (a j) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem.2 hzI, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, smul_eq_mul, ← hrg j,
      mul_comm]
  obtain ⟨k, α, y, hy, hα⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := A ⧸ I) hsum
  choose y' hy' using fun l ↦ Ideal.Quotient.mk_surjective (y l)
  have ht : ∀ j, a j - ∑ l, algebraMap R A (α j l) * y' l ∈ I := fun j ↦ by
    have hyj : Ideal.Quotient.mk I (a j) = ∑ l, α j l • y l := hy j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, hyj, sub_eq_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, Ideal.Quotient.mk_algebraMap, hy', Algebra.smul_def]
  have hz : ∑ j, a j • (g j : A) =
      ∑ j, algebraMap R A (r j) * (a j - ∑ l, algebraMap R A (α j l) * y' l) := by
    have h0 : ∑ j, algebraMap R A (r j) * ∑ l, algebraMap R A (α j l) * y' l = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, hα, map_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero, smul_eq_mul, ← hrg, mul_comm]
  rw [hz]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (hr j)) (ht j)
