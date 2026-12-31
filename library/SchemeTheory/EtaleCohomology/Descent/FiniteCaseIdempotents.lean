/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseIdempotents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TotallySplit
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseDecomposition
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrim
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize

/-!
# Finite algebras over an étale neighbourhood

## Main results

* `DCAG.EtaleCohomology.exists_etale_tensor_algEquiv_pi`: for a finite `A`-algebra `B` and étale
  `B`-algebras `C k` that cover `Spec B`, there is an étale `A`-algebra `A₁` such that `B ⊗_A A₁` is
  a finite product of algebras over the `C k`.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace DCAG.EtaleCohomology

attribute [local instance] Algebra.TensorProduct.rightAlgebra awayTensorRightAlgebra

/-- The two homomorphisms from `B` to `(A' ⊗_A B) ⊗_B C` are equal. -/
theorem algebraMap_algebraMap_tensorBaseChange {A A' B C : Type*} [CommRing A] [CommRing A']
    [CommRing B] [CommRing C] [Algebra A A'] [Algebra A B] [Algebra B C] (x : B) :
    algebraMap (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] C) (algebraMap B (A' ⊗[A] B) x) =
      algebraMap C ((A' ⊗[A] B) ⊗[B] C) (algebraMap B C x) := by
  change (algebraMap B (A' ⊗[A] B) x) ⊗ₜ[B] (1 : C) = (1 : A' ⊗[A] B) ⊗ₜ[B] (algebraMap B C x)
  rw [Algebra.algebraMap_eq_smul_one x, Algebra.algebraMap_eq_smul_one x, TensorProduct.smul_tmul]

/-- Let `B` be finite over `A`, `C` an étale `B`-algebra with surjective `Spec C ⟶ Spec B`, and `p`
a prime of `A`. Then there are an étale `A`-algebra `A₁` with a prime over `p` and an isomorphism of
`B ⊗_A A₁` with a finite product of algebras over `C`. -/
theorem exists_etale_tensor_algEquiv_pi_of_surjective {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Module.Finite A B]
    [Algebra.Etale B C] (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap B C)))
    (p : Ideal A) [p.IsPrime] :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (p₁ : Ideal A₁) (_ : p₁.IsPrime) (_ : p₁.LiesOver p)
      (L : Type u) (_ : Finite L) (F : L → Type u) (_ : ∀ l, CommRing (F l))
      (_ : ∀ l, Algebra B (F l)) (_ : ∀ l, Algebra C (F l))
      (_ : ∀ l, IsScalarTower B C (F l)),
      Nonempty ((B ⊗[A] A₁) ≃ₐ[B] (∀ l, F l)) := by
  obtain ⟨A', _, _, _, p', _, _, n, b, c, hb, hc, ⟨hbfin, hbuniq, -, hblast⟩,
    ⟨hcfin, hcuniq, hcres, hclast⟩⟩ :=
    exists_etale_completeOrthogonalIdempotents_tensorBaseChange (A := A) (B := B) (C := C) p
  obtain ⟨a, hap, L, hLfin, F, _, _, _, hFtower, ⟨ε⟩⟩ :=
    exists_away_algEquiv_pi_of_completeOrthogonalIdempotents
      (surjective_comap_tensorBaseChange A' hsurj) p' b c hb hc hbfin hbuniq
      hblast hcfin hcuniq hcres hclast
  let instB : ∀ l, Algebra B (F l) := fun l ↦
    ((algebraMap (A' ⊗[A] B) (F l)).comp (algebraMap B (A' ⊗[A] B))).toAlgebra
  let instC : ∀ l, Algebra C (F l) := fun l ↦
    ((algebraMap ((A' ⊗[A] B) ⊗[B] C) (F l)).comp
      (algebraMap C ((A' ⊗[A] B) ⊗[B] C))).toAlgebra
  have htow (l) : IsScalarTower B C (F l) := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] C) (F l) _).trans
      (congrArg _ (algebraMap_algebraMap_tensorBaseChange x))
  exact ⟨Localization.Away a, inferInstance, inferInstance,
    Algebra.Etale.comp A A' (Localization.Away a),
    p'.map (algebraMap A' (Localization.Away a)),
    isPrime_map_algebraMap_of_notMem a p' hap,
    liesOver_map_algebraMap_of_notMem a p p' hap, L, hLfin, F, inferInstance,
    instB, instC, htow, ⟨AlgEquiv.ofRingEquiv
      (f := (tensorLocalizationAwayEquivLeft A A' B a).toRingEquiv.trans ε.toRingEquiv)
      fun x ↦ by
        change ε (tensorLocalizationAwayEquivLeft A A' B a (algebraMap B _ x)) = _
        rw [AlgEquiv.commutes]
        change ε (algebraMap (A' ⊗[A] B) _ (algebraMap B (A' ⊗[A] B) x)) = _
        rw [AlgEquiv.commutes]
        rfl⟩⟩

/-- Let `B` be finite over `A`, `C k` finitely many étale `B`-algebras whose spectra cover `Spec B`,
and `p` a prime of `A`. Then there are an étale `A`-algebra `A₁` with a prime over `p` and an
isomorphism of `B ⊗_A A₁` with a finite product of `B`-algebras, each an algebra over some `C k`. -/
theorem exists_etale_tensor_algEquiv_pi {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] {K : Type u} [Finite K] (C : K → Type u) [∀ k, CommRing (C k)]
    [∀ k, Algebra B (C k)] [∀ k, Algebra.Etale B (C k)]
    (hcov : ∀ q : PrimeSpectrum B, ∃ k, q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (C k))))
    (p : Ideal A) [p.IsPrime] :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (p₁ : Ideal A₁) (_ : p₁.IsPrime) (_ : p₁.LiesOver p)
      (L : Type u) (_ : Finite L) (κ : L → K) (F : L → Type u) (_ : ∀ l, CommRing (F l))
      (_ : ∀ l, Algebra B (F l)) (_ : ∀ l, Algebra (C (κ l)) (F l))
      (_ : ∀ l, IsScalarTower B (C (κ l)) (F l)),
      Nonempty ((B ⊗[A] A₁) ≃ₐ[B] (∀ l, F l)) := by
  classical
  let : Algebra A (∀ k, C k) :=
    ((algebraMap B (∀ k, C k)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (∀ k, C k) := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨A₁, _, _, _, p₁, _, _, L, _, F, _, _, _, _, ⟨ε⟩⟩ :=
    exists_etale_tensor_algEquiv_pi_of_surjective (A := A) (B := B) (C := ∀ k, C k)
      (surjective_comap_algebraMap_pi C hcov) p
  choose G hGring hGalgB hGalgC hGtower hGequiv using fun l ↦
    exists_pi_algEquiv_of_algebra_pi (B := B) C (F l)
  exact ⟨A₁, ‹_›, ‹_›, ‹_›, p₁, ‹_›, ‹_›, L × K, inferInstance, Prod.snd,
    fun lk ↦ G lk.1 lk.2, fun lk ↦ hGring lk.1 lk.2, fun lk ↦ hGalgB lk.1 lk.2,
    fun lk ↦ hGalgC lk.1 lk.2, fun lk ↦ hGtower lk.1 lk.2,
    ⟨ε.trans ((AlgEquiv.piCongrRight fun l ↦ (hGequiv l).some).trans (piProdAlgEquiv B G))⟩⟩

end DCAG.EtaleCohomology
