/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/FlatOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization

/-!
# The relative dualizing module is flat over the base

For a flat quasi-finite homomorphism of Noetherian rings the relative dualizing module is flat over
the base ring.

## Main results

* `DCAG.Discriminant.dualizingModule_flat`: the relative dualizing module of a flat quasi-finite
  homomorphism of Noetherian rings is flat over the base ring.

## References

* [Stacks Project, Tag 0BVE](https://stacks.math.columbia.edu/tag/0BVE)
-/

@[expose] public section

universe u v w x y

open scoped TensorProduct

/-- Let `M` be a module over an `A`-algebra `B`, `C` a flat `B`-algebra and `Q` a prime of `C` over
`q`. If `C ⊗ M` is flat over `A`, then so is `M_q`. -/
theorem flat_atPrime_of_isBaseChange {A B C M N : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Module.Flat B C]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    [AddCommGroup N] [Module B N] [Module C N] [Module A N] [IsScalarTower B C N]
    [IsScalarTower A C N] [Module.Flat A N] {f : M →ₗ[B] N} (hf : IsBaseChange C f)
    (q : Ideal B) [q.IsPrime] (Q : Ideal C) [Q.IsPrime] [Q.LiesOver q] :
    Module.Flat A (LocalizedModule.AtPrime q M) := by
  let Cq := Localization.AtPrime Q
  let : Algebra (Localization.AtPrime q) Cq := Localization.AtPrime.algebraOfLiesOver q Q
  have : Module.Flat B Cq := .trans B C Cq
  have : Module.Flat (Localization.AtPrime q) Cq :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime q) q.primeCompl Cq).mpr inferInstance
  have : Module.FaithfullyFlat (Localization.AtPrime q) Cq := .of_flat_of_isLocalHom
  have hN : IsBaseChange Cq (TensorProduct.mk C Cq N 1) := TensorProduct.isBaseChange _ _ _
  have hM := IsLocalizedModule.isBaseChange q.primeCompl (Localization.AtPrime q)
    (LocalizedModule.mkLinearMap q.primeCompl M)
  have hg := (IsBaseChange.comp_iff (T := Cq) hM (h := hM.lift
    ((TensorProduct.mk C Cq N 1).restrictScalars B ∘ₗ f))).mp
    (by rw [hM.lift_comp]; exact hf.comp hN)
  have : Module.Flat A (Cq ⊗[C] N) := Module.Flat.tensorProduct_of_flat_left (A := A) (C := C)
    (D := Cq) (P := N)
  have : Module.Flat A (Cq ⊗[Localization.AtPrime q] LocalizedModule.AtPrime q M) :=
    .of_linearEquiv (hg.equiv.restrictScalars A)
  exact .of_tensorProduct_of_faithfullyFlat (A := A) (C := Localization.AtPrime q) (D := Cq)

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- For a finite flat algebra over a Noetherian ring the relative dualizing module is the dual of
the algebra. -/
private lemma dualizingModule_flat_of_finite_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Module.Finite A B] [Module.Flat A B] (F : FiniteOpenFactorization.{u, v, w} A B) :
    letI : Module A (dualizingModule F) := Module.compHom (dualizingModule F) (algebraMap A B)
    Module.Flat A (dualizingModule F) := by
  let : Module B (Module.Dual A B) := algebraDualModule A B
  let : Module A (dualizingModule F) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (dualizingModule F) := .of_compHom A B _
  have : IsScalarTower A B (Module.Dual A B) := .of_algebraMap_smul fun a f ↦ by
    ext x
    simp [← Algebra.smul_def]
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : Module.Flat A (Module.Dual A B) := .of_projective
  exact .of_linearEquiv (((dualizingModuleEquiv F (selfFactorization A B)).trans
    selfFactorizationDualEquiv).restrictScalars A)

/-- If an away localization of the target is finite and flat over the base, then the scalar
extension of the relative dualizing module to it is flat over the base. -/
private lemma flat_tensorProduct_dualizingModule_of_finite_flat
    {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] [IsNoetherianRing A]
    (e : B) [IsLocalization.Away e C] (F : FiniteOpenFactorization.{u, v, x} A B)
    [Module.Finite A C] [Module.Flat A C] : Module.Flat A (C ⊗[B] dualizingModule F) := by
  let : Module A (dualizingModule (locFact (Bg := C) e F)) := Module.compHom _ (algebraMap A C)
  have : IsScalarTower A C (dualizingModule (locFact (Bg := C) e F)) := .of_compHom A C _
  have := dualizingModule_flat_of_finite_flat (locFact (Bg := C) e F)
  exact .of_linearEquiv ((dualizingTensorLocalizationEquiv (Bg := C) e F).restrictScalars A)

/-- Let `A → A'` be étale and `e ∈ A' ⊗ B` such that `(A' ⊗ B)_e` is finite over `A'`. Then
`ω_{B/A}` is flat over `A` at the primes of `B` that lie below a prime of `A' ⊗ B` without `e`. -/
private lemma flat_atPrime_dualizingModule_of_etale
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Module.Flat A B] (F : FiniteOpenFactorization.{u, v, w} A B) [Module A (dualizingModule F)]
    [IsScalarTower A B (dualizingModule F)] {A' : Type x} [CommRing A'] [Algebra A A']
    [Algebra.Etale A A'] (e : A' ⊗[A] B) [Module.Finite A' (Localization.Away e)]
    (q : Ideal B) [q.IsPrime] (q' : Ideal (A' ⊗[A] B)) [hq' : q'.IsPrime] (he : e ∉ q')
    (hq : q'.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom = q) :
    Module.Flat A (LocalizedModule.AtPrime q (dualizingModule F)) := by
  let : Algebra B (A' ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing A A'
  have : Module.Flat A A' := Algebra.Smooth.flat A A'
  let C := Localization.Away e
  have : Module.Flat (A' ⊗[A] B) C := IsLocalization.flat C (Submonoid.powers e)
  have : Module.Flat A' C := .trans A' (A' ⊗[A] B) C
  have : Algebra.IsPushout A B A' (A' ⊗[A] B) := Algebra.IsPushout.symm inferInstance
  have : Module.Flat B (A' ⊗[A] B) := .isBaseChange A B A' (A' ⊗[A] B) Algebra.IsPushout.out
  have : Module.Flat B C := .trans B (A' ⊗[A] B) C
  let F' := F.baseChange A'
  let : Module B (dualizingModule F') := Module.compHom _ (algebraMap B (A' ⊗[A] B))
  have : IsScalarTower B (A' ⊗[A] B) (dualizingModule F') := .of_compHom B (A' ⊗[A] B) _
  have hf := (dualizingModule_isBaseChange_of_flat F A').comp
    (TensorProduct.isBaseChange (A' ⊗[A] B) (dualizingModule F') C)
  have := flat_tensorProduct_dualizingModule_of_finite_flat (C := C) e F'
  have : Module.Flat A (C ⊗[A' ⊗[A] B] dualizingModule F') := .trans A A' _
  have hdisj : Disjoint (Submonoid.powers e : Set (A' ⊗[A] B)) q' := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers e) C q' hq' hdisj
  have := IsLocalization.liesOver_map_of_isPrime_disjoint (Submonoid.powers e) C hdisj
  have : q'.LiesOver q := ⟨hq.symm⟩
  have : (q'.map (algebraMap _ C)).LiesOver q := Ideal.LiesOver.trans _ q' q
  exact flat_atPrime_of_isBaseChange hf q (q'.map (algebraMap _ C))

/-- The relative dualizing module of a flat quasi-finite homomorphism of Noetherian rings is flat
over the base ring. -/
@[stacks 0BVE]
lemma dualizingModule_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra.FiniteType A B]
    [Algebra.QuasiFinite A B] [Module.Flat A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) :
    letI : Module A (dualizingModule F) :=
      Module.compHom (dualizingModule F) (algebraMap A B)
    Module.Flat A (dualizingModule F) := by
  let : Module A (dualizingModule F) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (dualizingModule F) := .of_compHom A B _
  refine Module.flat_of_isLocalized_maximal B (dualizingModule F)
    (fun q _ ↦ LocalizedModule.AtPrime q (dualizingModule F))
    (fun q _ ↦ LocalizedModule.mkLinearMap q.primeCompl (dualizingModule F)) fun q hq ↦ ?_
  have := hq.isPrime
  have : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
  obtain ⟨A', _, _, _, _, _, _, e, _, q', _, _, hq'q, he, _, _, _⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (q.comap (algebraMap A B)) q
  exact flat_atPrime_dualizingModule_of_etale F e q q' he hq'q

end DCAG.Discriminant
