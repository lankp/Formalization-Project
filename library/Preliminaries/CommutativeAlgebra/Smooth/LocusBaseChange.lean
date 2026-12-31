/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/LocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.StacksAttribute
import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Smooth.Locus
public import Preliminaries.CommutativeAlgebra.Cotangent.H1BaseChange

/-!
# Flat base change of the smooth locus

Let `S` be an `R`-algebra of finite presentation and `S' = R' ⊗[R] S` its base change along a flat
map `R → R'`.

## Main results

* `Algebra.smoothLocus_comap_of_isPushout`: the smooth locus of `S'` over `R'` is the preimage of
  that of `S` over `R`.
* `DCAG.Smooth.FieldExtensionInvariance.isSmoothAt_iff_isSmoothAt_of_isPushout`: `S` is smooth at a
  prime if and only if `S'` is smooth at a prime over it.
* `Algebra.isSmoothAt_iff_isSmoothAt_of_isPushout`: the same for an algebra of finite type over a
  field.

## References

* [Stacks Project, Tag 00TG](https://stacks.math.columbia.edu/tag/00TG)
* [Stacks Project, Tag 02UQ](https://stacks.math.columbia.edu/tag/02UQ)
-/

@[expose] public section

namespace DCAG.Smooth.LocusFlatBaseChange

open TensorProduct

/-- Vanishing of the localization of `M` at `p`, read on an arbitrary model of it.  The sibling of
`Module.mem_freeLocus_of_isLocalization` for the support; `Module.notMem_support_iff` is the case
`f := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M`. -/
private lemma notMem_support_iff_subsingleton {A M Mp : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup Mp] [Module A Mp] (p : PrimeSpectrum A) (f : M →ₗ[A] Mp)
    [IsLocalizedModule p.asIdeal.primeCompl f] :
    p ∉ Module.support A M ↔ Subsingleton Mp := by
  rw [Module.notMem_support_iff]
  exact (IsLocalizedModule.iso p.asIdeal.primeCompl f).subsingleton_congr

/-- The base change of `X` to `D` computed through two intermediate algebras `B` and `C` of
`A → D`: both sides are `D ⊗[A] X`, by `TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
private noncomputable def baseChangeComparison (A B C D : Type*) [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D]
    [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] (X : Type*) [AddCommGroup X]
    [Module A X] : D ⊗[B] (B ⊗[A] X) ≃ₗ[D] D ⊗[C] (C ⊗[A] X) :=
  AlgebraTensorModule.cancelBaseChange A B D D X ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A C D D X).symm

/-- Let `A → B` be faithfully flat with `A` local. A finitely presented `A`-module with free base
change to `B` is free. See also [SGA, 1 VIII 1.11]. -/
private lemma free_of_free_baseChange (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [Module.FaithfullyFlat A B] (M : Type*) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] [Module.Free B (B ⊗[A] M)] : Module.Free A M :=
  have : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  Module.free_of_flat_of_isLocalRing

section Flat

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

/-- At a prime `P` of `B` over `p`, the localization map `A_p → B_P` of a flat `A → B` is
faithfully flat (Lemma 00HR), and `B_P` is an `A_p`-algebra compatible with `A`. -/
private lemma exists_faithfullyFlat_localization (A : Type*) {B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Module.Flat A B] (p : Ideal A) (P : Ideal B) [p.IsPrime]
    [P.IsPrime] [P.LiesOver p] :
    ∃ _ : Algebra (Localization.AtPrime p) (Localization.AtPrime P),
      IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P) ∧
      Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime P) := by
  let alg := Localization.AtPrime.algebraOfLiesOver p P
  exact ⟨alg, inferInstance, .of_flat_of_isLocalHom⟩

/-- Along a flat ring map `A → B` the support of a module pulls back to the support of its base
change.  At a prime `P` of `B` lying over `p` the local map `A_p → B_P` is flat, hence faithfully
flat (Lemma 00HR), and a faithfully flat base change reflects vanishing. -/
private lemma comap_support_eq_of_flat (N : Type*) [AddCommGroup N] [Module A N] :
    PrimeSpectrum.comap (algebraMap A B) ⁻¹' Module.support A N
      = Module.support B (B ⊗[A] N) := by
  ext P
  set p := PrimeSpectrum.comap (algebraMap A B) P with hp
  have : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  obtain ⟨_, _, _⟩ := exists_faithfullyFlat_localization A p.asIdeal P.asIdeal
  set Ap := Localization.AtPrime p.asIdeal
  set Bp := Localization.AtPrime P.asIdeal
  rw [Set.mem_preimage, ← not_iff_not, ← hp,
    notMem_support_iff_subsingleton p (TensorProduct.mk A Ap N 1),
    notMem_support_iff_subsingleton P (TensorProduct.mk B Bp (B ⊗[A] N) 1),
    (baseChangeComparison A B Ap Bp N).subsingleton_congr,
    Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right Ap Bp]

/-- Along a flat ring map `A → B` the free locus of a finitely presented module pulls back to the
free locus of its base change.  One inclusion is `Module.comap_freeLocus_le`, which needs no
flatness; the other is `free_of_free_baseChange` over the local ring `A_p`. -/
private lemma comap_freeLocus_eq_of_flat (M : Type*) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] :
    PrimeSpectrum.comap (algebraMap A B) ⁻¹' Module.freeLocus A M
      = Module.freeLocus B (B ⊗[A] M) := by
  refine Module.comap_freeLocus_le.antisymm fun P hP ↦ ?_
  set p := PrimeSpectrum.comap (algebraMap A B) P with hp
  have : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  obtain ⟨_, _, _⟩ := exists_faithfullyFlat_localization A p.asIdeal P.asIdeal
  set Ap := Localization.AtPrime p.asIdeal
  set Bp := Localization.AtPrime P.asIdeal
  rw [Module.mem_freeLocus_iff_tensor P Bp,
    Module.Free.iff_of_equiv (baseChangeComparison A B Ap Bp M)] at hP
  rw [Set.mem_preimage, ← hp, Module.mem_freeLocus_iff_tensor p Ap]
  exact free_of_free_baseChange Ap Bp _

end Flat

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `S` be of finite presentation over `R` and let `S' = R' ⊗_R S` with `R'` flat over `R`. The
smooth locus of `S'` over `R'` is the preimage of that of `S` over `R`. See also [EGA, IV 17.7.2],
[SGA, 1 II 4.13]. -/
@[stacks 00TG]
theorem _root_.Algebra.smoothLocus_comap_of_isPushout (R S R' S' : Type*)
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R']
    [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S'] [Algebra.FinitePresentation R S] [Module.Flat R R'] :
    PrimeSpectrum.comap (algebraMap S S') ⁻¹' Algebra.smoothLocus R S
      = Algebra.smoothLocus R' S' := by
  have hpo : Algebra.IsPushout R R' S S' := .symm inferInstance
  have : Module.Flat S S' :=
    Module.Flat.of_linearEquiv (Algebra.IsPushout.equiv R S R' S').toLinearEquiv.symm
  have : Algebra.FinitePresentation R' S' :=
    Algebra.FinitePresentation.equiv (Algebra.IsPushout.equiv R R' S S')
  rw [Algebra.smoothLocus_eq_compl_support_inter, Algebra.smoothLocus_eq_compl_support_inter,
    Set.preimage_inter, Set.preimage_compl, comap_support_eq_of_flat, comap_freeLocus_eq_of_flat,
    (DCAG.Cotangent.H1BaseChange.isBaseChange_h1Cotangent_map R S R' S').equiv.support_eq,
    Module.freeLocus_congr (KaehlerDifferential.tensorKaehlerEquiv R R' S S')]

end DCAG.Smooth.LocusFlatBaseChange

namespace DCAG.Smooth.FieldExtensionInvariance

/-- Let `S` be of finite presentation over `R` and let `S' = R' ⊗_R S` with `R'` flat over `R`. Then
`S` is smooth at a prime `q` if and only if `S'` is smooth at a prime over `q`. See also
[EGA, IV 17.7.2]. -/
theorem isSmoothAt_iff_isSmoothAt_of_isPushout (R S R' S' : Type*) [CommRing R]
    [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S']
    [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S'] [Algebra.FinitePresentation R S] [Module.Flat R R']
    (q : Ideal S) (q' : Ideal S') [q.IsPrime] [q'.IsPrime] [q'.LiesOver q] :
    Algebra.IsSmoothAt R q ↔ Algebra.IsSmoothAt R' q' := by
  obtain rfl : q = q'.under S := q'.over_def q
  exact Set.ext_iff.mp (Algebra.smoothLocus_comap_of_isPushout R S R' S') ⟨q', ‹_›⟩

/-- Let `S` be of finite type over a field `k` and let `S' = K ⊗_k S`. Then `S` is smooth over `k`
at a prime `q` if and only if `S'` is smooth over `K` at a prime over `q`. -/
@[stacks 02UQ]
theorem _root_.Algebra.isSmoothAt_iff_isSmoothAt_of_isPushout {k S K S' : Type*} [Field k]
    [CommRing S] [CommRing K] [CommRing S'] [Algebra k S] [Algebra k K] [Algebra S S']
    [Algebra K S'] [Algebra k S'] [IsScalarTower k K S'] [IsScalarTower k S S']
    [Algebra.IsPushout k S K S'] [Algebra.FiniteType k S] (q : Ideal S) (q' : Ideal S')
    [q.IsPrime] [q'.IsPrime] [q'.LiesOver q] :
    Algebra.IsSmoothAt k q ↔ Algebra.IsSmoothAt K q' :=
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  FieldExtensionInvariance.isSmoothAt_iff_isSmoothAt_of_isPushout k S K S' q q'

end DCAG.Smooth.FieldExtensionInvariance
