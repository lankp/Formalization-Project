/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TensorProduct/LocalAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor products of local algebras

## Main results

* `isLocalRing_tensorProduct_of_isIntegral`: let `A → B` and `A → C` be local homomorphisms of local
  rings with `C` integral over `A`. If the residue field of `B` or that of `C` is purely inseparable
  over that of `A`, then `D = B ⊗_A C` is local, and `B → D` and `C → D` are local.

## Implementation notes

A maximal ideal of `D` lies over the maximal ideals of `B` and of `C`, so it is the preimage of a
prime of `κ(B) ⊗_{κ(A)} κ(C)`. This ring has only one prime, since one of the two extensions is
purely inseparable.

## References

* [Stacks Project, Tag 092Y](https://stacks.math.columbia.edu/tag/092Y)
-/

@[expose] public section

open IsLocalRing TensorProduct

/-- If `L` or `M` is purely inseparable over `K`, then `L ⊗[K] M` has only one prime ideal. -/
private lemma subsingleton_primeSpectrum_tensorProduct {K L M : Type*} [Field K] [Field L]
    [Field M] [Algebra K L] [Algebra K M] (h : IsPurelyInseparable K M ∨ IsPurelyInseparable K L) :
    Subsingleton (PrimeSpectrum (L ⊗[K] M)) := by
  obtain _ | _ := h
  · exact (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable K M L).injective.subsingleton
  · have := (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable K L M).injective.subsingleton
    exact (PrimeSpectrum.comapEquiv
      (Algebra.TensorProduct.comm K L M).toRingEquiv).injective.subsingleton

section

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [IsLocalRing A] [IsLocalRing B]
  [IsLocalRing C] [Algebra A B] [Algebra A C] [IsLocalHom (algebraMap A B)] [Algebra.IsIntegral A C]

omit [IsLocalRing A] [IsLocalRing C] [IsLocalHom (algebraMap A B)] in
private lemma comap_includeLeft_eq_maximalIdeal (M : Ideal (B ⊗[A] C)) [M.IsMaximal] :
    M.comap (algebraMap B (B ⊗[A] C)) = maximalIdeal B :=
  have : Algebra.IsIntegral B (B ⊗[A] C) := .tensorProduct A B C
  eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)

private lemma comap_includeRight_eq_maximalIdeal (M : Ideal (B ⊗[A] C)) [M.IsMaximal] :
    M.comap (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C) = maximalIdeal C := by
  refine eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) _ ?_)
  have h : (M.comap (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C)).under A =
      ((M.comap (algebraMap B (B ⊗[A] C))).comap (algebraMap A B)) := by
    ext a
    simp [Ideal.under, Ideal.mem_comap]
  rw [h, comap_includeLeft_eq_maximalIdeal, maximalIdeal_comap]
  infer_instance

/-- The kernel of `B ⊗[A] C → κ(B) ⊗[A] κ(C)` lies in every maximal ideal. -/
private lemma ker_map_residue_le (M : Ideal (B ⊗[A] C)) [M.IsMaximal] :
    RingHom.ker (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B (ResidueField B))
      (IsScalarTower.toAlgHom A C (ResidueField C))) ≤ M := by
  rw [Algebra.TensorProduct.map_ker _ _ residue_surjective residue_surjective, sup_le_iff,
    Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  exact ⟨ker_residue.le.trans (comap_includeLeft_eq_maximalIdeal A B C M).ge,
    ker_residue.le.trans (comap_includeRight_eq_maximalIdeal A B C M).ge⟩

end

/-- Let `A → B` and `A → C` be local homomorphisms of local rings with `C` integral over `A`. If the
residue field of `B` or that of `C` is purely inseparable over that of `A`, then `D = B ⊗_A C` is
local, and `B → D` and `C → D` are local. -/
@[stacks 092Y, ega "0 22.5.5" "partial"]
theorem isLocalRing_tensorProduct_of_isIntegral
    (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra A C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)]
    [Algebra.IsIntegral A C]
    (hins :
      @IsPurelyInseparable (ResidueField A) (ResidueField C) _ _
        (IsLocalRing.ResidueField.map (algebraMap A C)).toAlgebra ∨
      @IsPurelyInseparable (ResidueField A) (ResidueField B) _ _
        (IsLocalRing.ResidueField.map (algebraMap A B)).toAlgebra) :
    IsLocalRing (TensorProduct A B C) ∧
      IsLocalHom (Algebra.TensorProduct.includeLeftRingHom : B →+* TensorProduct A B C) ∧
      IsLocalHom ((Algebra.TensorProduct.includeRight : C →ₐ[A] TensorProduct A B
          C).toRingHom) := by
  have : CompatibleSMul A (ResidueField A) (ResidueField B) (ResidueField C) :=
    .of_algebraMap_surjective _ _ residue_surjective
  let e := Algebra.TensorProduct.equivOfCompatibleSMul (ResidueField A) A A (ResidueField B)
    (ResidueField C)
  have hB : (ResidueField.map (algebraMap A B)).toAlgebra = ResidueField.instAlgebra :=
    Algebra.algebra_ext _ _ (residue_surjective.forall.2 fun _ ↦ rfl)
  have hC : (ResidueField.map (algebraMap A C)).toAlgebra = ResidueField.instAlgebra :=
    Algebra.algebra_ext _ _ (residue_surjective.forall.2 fun _ ↦ rfl)
  rw [hB, hC] at hins
  have := subsingleton_primeSpectrum_tensorProduct hins
  have := (PrimeSpectrum.comapEquiv e.toRingEquiv).injective.subsingleton
  let π := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B (ResidueField B))
    (IsScalarTower.toAlgHom A C (ResidueField C))
  have hπ : Function.Surjective π :=
    Algebra.TensorProduct.map_surjective _ _ residue_surjective residue_surjective
  have : Nontrivial (B ⊗[A] C) := (e.toAlgHom.comp π).toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (B ⊗[A] C)
  have : IsLocalRing (B ⊗[A] C) := .of_unique_max_ideal ⟨M, hM, fun N hN ↦ by
    have h (N : Ideal (B ⊗[A] C)) [N.IsMaximal] :
        ∃ P : PrimeSpectrum (ResidueField B ⊗[A] ResidueField C), N = P.asIdeal.comap π :=
      ⟨⟨N.map π, (Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
        (ker_map_residue_le A B C N)).isPrime⟩, by
        rw [Ideal.comap_map_of_surjective' _ hπ, sup_eq_left.2 (ker_map_residue_le A B C N)]⟩
    obtain ⟨⟨P, hP⟩, Q, hQ⟩ := And.intro (h N) (h M)
    rw [hP, hQ, Subsingleton.elim P Q]⟩
  exact ⟨this, ((local_hom_TFAE _).out 1 5).2 (comap_includeLeft_eq_maximalIdeal A B C _),
    ((local_hom_TFAE _).out 1 5).2 (comap_includeRight_eq_maximalIdeal A B C _)⟩
