/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Homology.DerivedCategory.DerivedTensorProduct
public import FourierMukai.ForStacks.Homology.DerivedCategory.ResidueFieldLocalizing
public import StacksFrontier.Algebra.Homology.PseudoCoherentLocalVanishing
public import StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatExactPairing
public import StacksFrontier.Homology.LeftDual
public import StacksFrontier.Homology.Perfect.Basic
public import StacksFrontier.Homology.TorAmplitude.Comparison

/-!
# Perfect complexes with a given support

Let `R` be a commutative ring.  A perfect object of `D(R)` has a dual for the derived tensor
product.  For finitely many elements `f₁, …, fₙ` of `R` the Koszul object `N` of `D(R)`, the
iterated cone of the multiplications by the `fᵢ` (`StacksDraft.PseudoCoherence.iteratedSmulCone`),
is perfect, and `κ(q) ⊗ N ≠ 0` exactly for the primes `q` that contain all `fᵢ`.

## Main results

* `DerivedCategory.exists_exactPairing_of_isPerfect`: perfect objects have duals.
* `DerivedCategory.isZero_residueFieldObj_tensorObj_iteratedSmulCone_iff`: the support of the Koszul
  object of a finite list of elements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FNS.
* [ILN15] S. B. Iyengar, J. Lipman, A. Neeman, *Relation between two twisted inverse image
  pseudofunctors in duality theory*, Compos. Math. 151 (2015), Appendix A.

## Tags

derived category, perfect complex, support, Koszul complex
-/

public section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory StacksDraft.Perfect
  StacksDraft.PseudoCoherence
open scoped DerivedCategory.DerivedTensor

namespace DerivedCategory

variable {R : Type u} [CommRing R]

attribute [local instance] HasDerivedCategory.standard

/-- **A perfect object has a dual** for the derived tensor product (Stacks 0FNS). -/
theorem exists_exactPairing_of_isPerfect {C : DerivedCategory (ModuleCat.{u} R)}
    (hC : IsPerfect C) : ∃ C', Nonempty (ExactPairing C C') := by
  let := CochainComplex.Koszul.koszulSymmetric R
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := hC
  obtain ⟨N, p, ⟨a', b', ha', hb'⟩, -⟩ :=
    (CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).2 P ⟨a, b, ha, hb⟩
      fun i ↦ ⟨hf i, hp i⟩
  have hN (i : ℤ) := (((CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).1
    P N p).2.2.2.1 i).2
  have hPf := StacksDraft.TorAmplitude.kFlat_of_isStrictlyLE_projective P b fun i ↦
    (IsProjective.iff_projective _).1 (hp i)
  have hNf := StacksDraft.TorAmplitude.kFlat_of_isStrictlyLE_projective N b' fun i ↦
    (IsProjective.iff_projective _).1 (hN i)
  let q : ExactPairing (Q.obj P) (Q.obj N) := CochainComplex.KFlatMonoidal.exactPairingQ _
    (CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso R) hPf hNf
  exact ⟨Q.obj N, ⟨exactPairingCongrLeft e⟩⟩

/-- **The support of the Koszul object** of a list of elements of `R`: `κ(q) ⊗ N(l) = 0` if and only
if some element of `l` is outside `q`. -/
theorem isZero_residueFieldObj_tensorObj_iteratedSmulCone_iff (q : PrimeSpectrum R) (l : List R) :
    IsZero (residueFieldObj q ⊗ iteratedSmulCone l) ↔
      ∃ a ∈ l, a ∉ q.asIdeal := by
  induction l with
  | nil =>
    refine iff_of_false (fun h ↦ not_isZero_residueFieldObj q (h.of_iso (?_ : _ ≅ _))) (by simp)
    exact (ρ_ _).symm ≪≫ whiskerLeftIso _ (DerivedTensor.unitIso R)
  | cons s l ih =>
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons s l
    have h₁ := Triangle.isZero₃_iff_isIso₁ _
      ((tensorLeft (residueFieldObj q)).map_distinguished _ hT)
    have h₂ : residueFieldObj q ◁ (s • 𝟙 (iteratedSmulCone l)) =
        (s • 𝟙 (residueFieldObj q)) ▷ iteratedSmulCone l := by
      rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
        id_whiskerRight]
    have h₃ : IsZero (residueFieldObj q ⊗ iteratedSmulCone (s :: l)) ↔
        IsIso ((s • 𝟙 (residueFieldObj q)) ▷ iteratedSmulCone l) := h₂ ▸ h₁
    rw [h₃, List.exists_mem_cons_iff, ← ih]
    by_cases hs : s ∈ q.asIdeal
    · rw [smul_id_residueFieldObj hs, MonoidalPreadditive.zero_whiskerRight]
      simp [hs, isIsoZero_iff_source_target_isZero]
    · have := isIso_smul_id_residueFieldObj hs
      exact iff_of_true inferInstance (.inl hs)

end DerivedCategory
