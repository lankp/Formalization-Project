/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Preliminaries.CommutativeAlgebra.Artinian.FiniteType
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange

/-!
# Quasi-finiteness of a base change

## Main results

* `Algebra.quasiFiniteAt_baseChange_iff`: for `R → S` of finite type, `R' → R' ⊗[R] S` is
  quasi-finite at a prime if and only if `R → S` is quasi-finite at its image in `Spec S`.

## References

* [StacksProject 00PP](https://stacks.math.columbia.edu/tag/00PP)
* [StacksProject 00PJ](https://stacks.math.columbia.edu/tag/00PJ)
* [StacksProject 00P4](https://stacks.math.columbia.edu/tag/00P4)
* [StacksProject 00PL](https://stacks.math.columbia.edu/tag/00PL)

## Tags

quasi-finite ring map, base change, tensor product, fibre, finite type algebra
-/

@[expose] public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace DCAG.QuasiFinite.BaseChangeInvariance

/-- An algebra `S` of finite type over an Artinian ring is quasi-finite at a prime `𝔮` if and only
if `Spec S` has dimension `0` at `𝔮`. -/
private lemma quasiFiniteAt_iff_topologicalKrullDimAt_eq_zero (k S : Type*) [CommRing k]
    [IsArtinianRing k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (𝔮 : Ideal S)
    [𝔮.IsPrime] :
    Algebra.QuasiFiniteAt k 𝔮 ↔
      topologicalKrullDimAt (PrimeSpectrum S) ⟨𝔮, ‹_›⟩ = 0 := by
  have h : IsOpen {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)} ↔
      topologicalKrullDimAt (PrimeSpectrum S) ⟨𝔮, ‹_›⟩ = 0 :=
    (PrimeSpectrum.isOpen_singleton_tfae_and_exists_algEquiv_prod_of_finiteType
      k 𝔮 (Localization.AtPrime 𝔮)).1.out 1 4
  rw [← h]
  exact ⟨fun _ ↦ (Algebra.QuasiFiniteAt.isClopen_singleton (R := k) ⟨𝔮, ‹_›⟩).isOpen,
    fun h ↦ Algebra.QuasiFiniteAt.of_isOpen_singleton ⟨𝔮, ‹_›⟩ h⟩

/-- Let `T` be the base change of a `k`-algebra `F` of finite type to an extension field `K`. Then
`T` is quasi-finite over `K` at a prime if and only if `F` is quasi-finite over `k` at its
preimage. -/
private lemma quasiFiniteAt_iff_comap_of_isPushout (k K F T : Type*) [Field k] [Field K]
    [CommRing F] [CommRing T] [Algebra k K] [Algebra k F] [Algebra k T] [Algebra K T]
    [Algebra F T] [IsScalarTower k K T] [IsScalarTower k F T] [Algebra.IsPushout k K F T]
    [Algebra.FiniteType k F] (Q : Ideal T) [Q.IsPrime] :
    Algebra.QuasiFiniteAt K Q ↔ Algebra.QuasiFiniteAt k (Q.comap (algebraMap F T)) := by
  have : Algebra.FiniteType K T :=
    .of_surjective (Algebra.IsPushout.equiv k K F T).toAlgHom
      (Algebra.IsPushout.equiv k K F T).surjective
  rw [quasiFiniteAt_iff_topologicalKrullDimAt_eq_zero K T Q,
    quasiFiniteAt_iff_topologicalKrullDimAt_eq_zero k F (Q.comap (algebraMap F T)),
    ← Algebra.IsPushout.topologicalKrullDimAt_comap_eq k K F T ⟨Q, ‹_›⟩]
  rfl

/-- Quasi-finiteness at a prime is preserved by isomorphisms of algebras. -/
private lemma quasiFiniteAt_comap_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : Ideal A) [p.IsPrime] [Algebra.QuasiFiniteAt R p]
    (e : B ≃ₐ[R] A) : Algebra.QuasiFiniteAt R (p.comap e.toAlgHom.toRingHom) :=
  Algebra.QuasiFiniteAt.of_surjectiveOnStalks p e.symm.toAlgHom
    (RingHom.surjectiveOnStalks_of_surjective e.symm.surjective) _ (by ext; simp)

/-- Let `R → S` be of finite type, let `R → R'` be a ring map, and let `𝔮'` be a prime of
`R' ⊗[R] S` over the prime `𝔮` of `S`. Then `R' → R' ⊗[R] S` is quasi-finite at `𝔮'` if and only if
`R → S` is quasi-finite at `𝔮`. -/
@[stacks 00PP]
theorem _root_.Algebra.quasiFiniteAt_baseChange_iff {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (R' : Type*) [CommRing R'] [Algebra R R']
    (𝔮 : Ideal S) [𝔮.IsPrime] (𝔮' : Ideal (R' ⊗[R] S)) [𝔮'.IsPrime]
    (h : 𝔮 = 𝔮'.comap Algebra.TensorProduct.includeRight.toRingHom) :
    Algebra.QuasiFiniteAt R' 𝔮' ↔ Algebra.QuasiFiniteAt R 𝔮 := by
  refine ⟨fun hqf ↦ ?_, fun hqf ↦ Algebra.QuasiFiniteAt.baseChange 𝔮 𝔮' h⟩
  let 𝔭' : Ideal R' := 𝔮'.under R'
  have : 𝔮'.LiesOver 𝔭' := ⟨rfl⟩
  let 𝔭 : Ideal R := 𝔭'.under R
  have : 𝔭'.LiesOver 𝔭 := ⟨rfl⟩
  have : 𝔮.LiesOver 𝔭 :=
    ⟨h ▸ (Ideal.under_under 𝔮').trans (Ideal.under_under (B := S) 𝔮').symm⟩
  let := Localization.AtPrime.algebraOfLiesOver 𝔭 𝔭'
  let e : 𝔭'.Fiber (R' ⊗[R] S) ≃ₐ[𝔭'.ResidueField]
      𝔭'.ResidueField ⊗[𝔭.ResidueField] (𝔭.Fiber S) :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).trans
      (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  let iso := PrimeSpectrum.primesOverOrderIsoFiber R' (R' ⊗[R] S) 𝔭'
  let Q' : Ideal (𝔭'.Fiber (R' ⊗[R] S)) := (iso ⟨𝔮', ‹_›, ‹_›⟩).asIdeal
  have hQ' : 𝔮' = Q'.comap Algebra.TensorProduct.includeRight.toRingHom :=
    congr($(iso.symm_apply_apply ⟨𝔮', ‹_›, ‹_›⟩).1).symm
  have : Algebra.QuasiFiniteAt 𝔭'.ResidueField Q' := .baseChange 𝔮' Q' hQ'
  have hQ := (quasiFiniteAt_iff_comap_of_isPushout 𝔭.ResidueField 𝔭'.ResidueField (𝔭.Fiber S)
    (𝔭'.ResidueField ⊗[𝔭.ResidueField] (𝔭.Fiber S)) _).mp
      (quasiFiniteAt_comap_algEquiv (R := 𝔭'.ResidueField) (A := 𝔭'.Fiber (R' ⊗[R] S))
        (B := 𝔭'.ResidueField ⊗[𝔭.ResidueField] (𝔭.Fiber S)) Q' e.symm)
  obtain ⟨Q, _, hQqf, hQc⟩ : ∃ (Q : Ideal (𝔭.Fiber S)) (_ : Q.IsPrime),
      Algebra.QuasiFiniteAt 𝔭.ResidueField Q ∧
        Q.comap Algebra.TensorProduct.includeRight.toRingHom = 𝔮 := by
    refine ⟨_, inferInstance, hQ, ?_⟩
    conv_rhs => rw [h, hQ']
    simp only [Ideal.comap_comap]
    congr 1; ext s
    simp [e, Algebra.TensorProduct.right_algebraMap_apply]
  exact Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField 𝔭 𝔮 Q hQc

end DCAG.QuasiFinite.BaseChangeInvariance
