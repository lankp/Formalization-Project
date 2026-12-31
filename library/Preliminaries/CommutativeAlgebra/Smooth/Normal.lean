/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE

/-!
# Smooth algebras over a normal ring

## Main results

* `IsNormalRing.of_forall_exists_away`: a ring is normal if every prime has a normal basic open
  neighbourhood.
* `Algebra.isNormalRing_of_smooth`: a smooth algebra over a normal ring is normal.

## References

* [Stacks Project, Tag 033C](https://stacks.math.columbia.edu/tag/033C)
-/

@[expose] public section

/-- Normality is local on the spectrum: if every prime `q` of `S` has an `f ∉ q` with `S_f`
normal, then `S` is normal, the localization `S_q` being a localization of `S_f`. -/
theorem IsNormalRing.of_forall_exists_away {S : Type*} [CommRing S]
    (H : ∀ (q : Ideal S) [q.IsPrime], ∃ f ∉ q, IsNormalRing (Localization.Away f)) :
    IsNormalRing S := by
  intro q hq
  obtain ⟨f, hf, hT⟩ := H q
  have hle : Submonoid.powers f ≤ q.primeCompl := Submonoid.powers_le.mpr hf
  let _ : Algebra (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ q.primeCompl hle
  have : IsScalarTower S (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ q.primeCompl hle
  have : IsLocalization (q.primeCompl.map (algebraMap S (Localization.Away f)))
      (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ q.primeCompl hle
  exact (hT.isLocalization (q.primeCompl.map (algebraMap S (Localization.Away f)))
    (Localization.AtPrime q)).of_isLocalRing

/-- A smooth algebra over a normal ring is a normal ring. See also [SGA, 1 II 3.1]. -/
@[stacks 033C]
theorem Algebra.isNormalRing_of_smooth (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] (hR : IsNormalRing R) : IsNormalRing S := by
  refine IsNormalRing.of_forall_exists_away fun q _ ↦ ?_
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R)
    (p := q)
  exact ⟨f, hf, IsNormalRing.of_etale (R := MvPolynomial (Fin n) R)
    (isNormalRing_mvPolynomial (Fin n) hR)⟩

open scoped TensorProduct in
/-- The base change of a normal ring `N` to a localization of a smooth `A`-algebra is normal:
`N ⊗[A] C` is smooth over `N`, hence normal by `Algebra.isNormalRing_of_smooth`, and `N ⊗[A] B` is
a localization of it. -/
theorem Algebra.isNormalRing_tensorProduct_of_smooth_of_isLocalization (A N C B : Type*)
    [CommRing A] [CommRing N] [CommRing C] [CommRing B] [Algebra A N] [Algebra A C] [Algebra A B]
    [Algebra C B] [IsScalarTower A C B] [Algebra.Smooth A C] (hN : IsNormalRing N)
    (S : Submonoid C) [IsLocalization S B] : IsNormalRing (N ⊗[A] B) := by
  have : Algebra.Smooth N (N ⊗[A] C) := Algebra.Smooth.baseChange A C N
  have hNC : IsNormalRing (N ⊗[A] C) := Algebra.isNormalRing_of_smooth N (N ⊗[A] C) hN
  let F : (N ⊗[A] C) →ₐ[A] (N ⊗[A] B) :=
    Algebra.TensorProduct.map (AlgHom.id A N) (IsScalarTower.toAlgHom A C B)
  let _ : Algebra (N ⊗[A] C) (N ⊗[A] B) := F.toRingHom.toAlgebra
  have : IsScalarTower N (N ⊗[A] C) (N ⊗[A] B) :=
    IsScalarTower.of_algebraMap_eq fun n ↦ by simp [RingHom.algebraMap_toAlgebra, F]
  have : IsLocalization (S.map (Algebra.TensorProduct.includeRight (R := A) (A := N)))
      (N ⊗[A] B) :=
    IsLocalization.tensorProduct_tensorProduct_right A N S B
      (by ext c; simp [RingHom.algebraMap_toAlgebra, F])
  exact hNC.isLocalization (S.map (Algebra.TensorProduct.includeRight (R := A) (A := N)))
    (N ⊗[A] B)
