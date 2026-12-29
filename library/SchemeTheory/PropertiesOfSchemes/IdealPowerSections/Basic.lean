/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections away from an ideal as a direct-limit target

For an ideal `I` of a commutative ring `A` and an `A`-module `M`, the inclusions between
successive powers of `I` make `n ↦ Hom_A(I ^ n, M)` into a direct system. This file constructs
the canonical map from its colimit to the sections of the quasi-coherent sheaf `M̃` over the
open complement of `V(I)`.

## Main results

* `canonicalMapToSections_restrict_ι` evaluates the canonical map on every basic open `D(f)`
  with `f ∈ I`: the representative `φ` of level `n` restricts to the fraction `φ(fⁿ) / fⁿ`.

## Implementation notes

The transition map from exponent `m` to exponent `n`, for `m ≤ n`, is precomposition with the
inclusion `I ^ n ⊆ I ^ m`. The target is expressed by evaluating Mathlib's tilde sheaf on the
open complement of the vanishing locus. The ring and the module have independent universes; both
are lifted to their maximum for Mathlib's tilde construction, and scalars are then restricted
back to `A`.

The section attached to a representative `φ` of level `n` is built pointwise. Over a prime `p`
not containing `I` one chooses some `f ∈ I` outside `p` and takes the fraction `φ(fⁿ)/fⁿ` in
`M_p`; this is independent of the choice of `f`, because for `f, g ∈ I` one has
`gⁿ · φ(fⁿ) = φ(gⁿfⁿ) = fⁿ · φ(gⁿ)`. Independence is isolated in `fractionSectionFun_apply`,
which is what makes the resulting function locally a fraction and makes the construction linear
in `φ` and compatible with the transition maps. No finite generation of `I` is needed here.

Finite generation of `I` enters only in the injectivity proof. There the vanishing of the section
attached to `φ : Hom_A(I ^ n, M)` says that for every `f ∈ I` some power of `f` kills `φ(fⁿ)`;
since `fⁿ • φ(a) = a • φ(fⁿ)` for `a ∈ I ^ n`, that power of `f` in fact annihilates the whole
image of `φ`. So `I` is contained in the radical of the annihilator of `Im φ`, and finite
generation turns this into `I ^ N ⊆ Ann(Im φ)` for a single `N`, whence `φ` restricted to
`I ^ (n + N) = I ^ n · I ^ N` vanishes and `φ` dies in the colimit.

## References

* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.StructureSheaf

universe u v w

namespace DCAG.AlgebraicGeometry.IdealPowerSections

/-!
### Fractions with denominators the `n`-th powers of the elements of an ideal
-/

section Fraction

/-- For a linear map on an ideal `S`, the elements `b • φ a` and `a • φ b` agree whenever
`a` and `b` lie in `S`: both are `φ (a * b)`. -/
public lemma smul_apply_comm {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {S : Ideal R} (φ : (S : Ideal R) →ₗ[R] N) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    b • φ ⟨a, ha⟩ = a • φ ⟨b, hb⟩ := by
  rw [← map_smul, ← map_smul]
  congr 1
  exact Subtype.ext (mul_comm b a)

end Fraction

/-!
### Scalar multiplication on the sections of a tilde sheaf
-/

/-!
### The canonical map of Tag 01PM
-/

variable (A : Type u) [CommRing A]

variable (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

/-! ### Construction of the canonical map -/

/-!
### Injectivity of the canonical map

This is the second assertion of Tag 01PM. It is the only place where the ideal is required to be
finitely generated.
-/

/-- A power of `f` annihilating `φ (f ^ n)` already annihilates the whole image of `φ`: for
`a ∈ I ^ n` one has `f ^ n • φ a = a • φ (f ^ n)`. -/
public lemma pow_mem_annihilator_range (n : ℕ) (φ : (I ^ n : Ideal A) →ₗ[A] M) {f : A}
    (hf : f ∈ I) {k : ℕ} (hk : f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ = 0) :
    f ^ (k + n) ∈ (LinearMap.range φ).annihilator := by
  refine Submodule.mem_annihilator.mpr ?_
  rintro m ⟨a, rfl⟩
  have h : (f ^ n) • φ a = (a : A) • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ :=
    smul_apply_comm (S := I ^ n) φ a.2 (Ideal.pow_mem_pow hf n)
  calc f ^ (k + n) • φ a = f ^ k • ((f ^ n) • φ a) := by rw [pow_add, mul_smul]
    _ = (a : A) • (f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩) := by rw [h, smul_comm]
    _ = 0 := by rw [hk, smul_zero]

/-- If for every `f ∈ I` some power of `f` annihilates `φ (f ^ n)` and `I` is finitely generated,
then `φ` vanishes on a higher power of `I`, hence dies in the colimit. -/
public lemma exists_comp_inclusion_eq_zero (hI : I.FG) (n : ℕ)
    (φ : (I ^ n : Ideal A) →ₗ[A] M)
    (h : ∀ (f : A) (hf : f ∈ I), ∃ k : ℕ, f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ = 0) :
    ∃ N : ℕ, φ ∘ₗ Submodule.inclusion
      (Ideal.pow_le_pow_right (I := I) (Nat.le_add_right n N)) = 0 := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (J := (LinearMap.range φ).annihilator)
    (fun f hf => by
      obtain ⟨k, hk⟩ := h f hf
      exact ⟨k + n, pow_mem_annihilator_range A I M n φ hf hk⟩) hI
  refine ⟨N, LinearMap.ext fun a => ?_⟩
  have hK : (I ^ n) * (I ^ N) ≤
      Submodule.map (Submodule.subtype (I ^ n : Ideal A)) (LinearMap.ker φ) :=
    Ideal.mul_le.mpr fun p hp m hm => by
      have hpm : (⟨p * m, Ideal.mul_mem_right _ _ hp⟩ : ↥(I ^ n : Ideal A)) =
          m • (⟨p, hp⟩ : ↥(I ^ n : Ideal A)) := Subtype.ext (mul_comm p m)
      have hzero : φ (⟨p * m, Ideal.mul_mem_right _ _ hp⟩ : ↥(I ^ n : Ideal A)) = 0 := by
        rw [hpm, map_smul]
        exact Submodule.mem_annihilator.mp (hN hm) _ ⟨⟨p, hp⟩, rfl⟩
      exact ⟨⟨p * m, Ideal.mul_mem_right _ _ hp⟩, hzero, rfl⟩
  have ha : (a : A) ∈ (I ^ n) * (I ^ N) := by
    rw [← pow_add]; exact a.2
  obtain ⟨b, hb, hba⟩ := hK ha
  have : Submodule.inclusion (Ideal.pow_le_pow_right (I := I) (Nat.le_add_right n N)) a = b :=
    Subtype.ext hba.symm
  simpa [this] using hb

end DCAG.AlgebraicGeometry.IdealPowerSections
