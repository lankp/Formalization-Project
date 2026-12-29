/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Projective/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertible modules and the Picard group of a ring

Let `R` be a commutative ring. An `R`-module `M` is *invertible* when tensoring with it is an
equivalence of the category of `R`-modules, and *trivial* when it is isomorphic to `R` itself.
Invertibility has two other descriptions: `M` is finite projective of rank one at every prime,
and `M` admits a tensor inverse. Any tensor inverse is then the linear dual of `M`, so the
invertible modules form a group under tensor product — the Picard group `CommRing.Pic R` — and
that group is trivial as soon as `R` is a domain with a normalizable gcd, in particular for a
unique factorization domain.

## Main results

* `Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse`: the three
  descriptions of an invertible module agree, and every tensor inverse is the linear dual.

## Implementation notes

Finite locally free modules are represented as finite projective modules, and constant rank one
is expressed by `Module.rankAtStalk` being identically one. Isomorphism of modules is a nonempty
type of linear equivalences, so that the statements stay in `Prop`.

## References

* [Stacks Project, Tag 0B8H](https://stacks.math.columbia.edu/tag/0B8H)
* [Stacks Project, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I)
* [Stacks Project, Tag 0BCH](https://stacks.math.columbia.edu/tag/0BCH)
-/

/-! ### Invertible and trivial modules -/

section

universe u

@[expose] public section

end

end

/-! ### Three descriptions of an invertible module -/

section

universe u v w

open TensorProduct

/-- For a finite projective `R`-module `M` and a submonoid `S` of `R`, the base change map
`Module.Dual.baseChange` from `Module.Dual R M` to the dual of `Localization S ⊗[R] M` is a
localization at `S`. -/
public theorem dual_baseChange_isLocalized {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] (S : Submonoid R) :
    IsLocalizedModule S (Module.Dual.baseChange (Localization S) (V := M)) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let A := Localization S
  let jM : M →ₗ[R] A ⊗[R] M := TensorProduct.mk R A M 1
  let jR : R →ₗ[R] A := Algebra.linearMap R A
  have h : IsLocalizedModule S (IsLocalizedModule.mapExtendScalars S jM jR A) := inferInstance
  convert h using 1
  ext f m
  change f m • (1 : A) = ((IsLocalizedModule.map S jM jR) f) (jM m)
  rw [IsLocalizedModule.map_apply]
  exact (Algebra.algebraMap_eq_smul_one (f m)).symm

/-- If `M` is finite projective of rank one at every prime, then its localization
`Localization.AtPrime P ⊗[R] M` at a maximal ideal `P` is an invertible module. -/
public theorem local_invertible_of_rankAtStalk_one {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1)
    (P : Ideal R) [P.IsMaximal] :
    Module.Invertible (Localization.AtPrime P)
      (Localization.AtPrime P ⊗[R] M) := by
  let A := Localization.AtPrime P
  have : Module.Flat R M := inferInstance
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank A (A ⊗[R] M) = 1 := by
    simpa [A] using
      (Module.rankAtStalk_eq_finrank_tensorProduct (M := M) ⟨P, inferInstance⟩).symm.trans
        (congrFun h ⟨P, inferInstance⟩)
  let e : A ≃ₗ[A] A ⊗[R] M := (Module.nonempty_linearEquiv_of_finrank_eq_one hrank).some
  exact Module.Invertible.congr e

/-- For `M` finite projective of rank one at every prime and a maximal ideal `P`, the
localization at `P` of `Module.Dual R M ⊗[R] M` is isomorphic to `Localization.AtPrime P`,
via evaluation of functionals (see `local_eval_equiv_tmul`). -/
public noncomputable def local_eval_equiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1)
    (P : Ideal R) [P.IsMaximal] :
    Localization.AtPrime P ⊗[R] (Module.Dual R M ⊗[R] M) ≃ₗ[Localization.AtPrime P]
      Localization.AtPrime P := by
  let S := P.primeCompl
  let A := Localization.AtPrime P
  have : IsLocalizedModule S (Module.Dual.baseChange A (V := M)) :=
    dual_baseChange_isLocalized S
  let eD : A ⊗[R] Module.Dual R M ≃ₗ[A] Module.Dual A (A ⊗[R] M) :=
    (IsLocalizedModule.isBaseChange S A (Module.Dual.baseChange A (V := M))).equiv
  letI : Module.Invertible A (A ⊗[R] M) := local_invertible_of_rankAtStalk_one h P
  exact AlgebraTensorModule.distribBaseChange R A (Module.Dual R M) M ≪≫ₗ
    TensorProduct.congr eD (.refl A (A ⊗[R] M)) ≪≫ₗ
    Module.Invertible.linearEquiv A (A ⊗[R] M)

/-- `local_eval_equiv` sends `a ⊗ (f ⊗ m)` to `a * f m`. -/
public theorem local_eval_equiv_tmul {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1)
    (P : Ideal R) [P.IsMaximal]
    (a : Localization.AtPrime P) (f : Module.Dual R M) (m : M) :
    local_eval_equiv h P (a ⊗ₜ[R] (f ⊗ₜ[R] m)) =
      a * algebraMap R (Localization.AtPrime P) (f m) := by
  simp [local_eval_equiv, Module.Invertible.linearEquiv,
    Module.Dual.baseChange_apply_tmul, contractLeft_apply,
    IsBaseChange.equiv_tmul, Algebra.smul_def, mul_comm]

/-- A finite projective `R`-module of rank one at every prime is invertible. -/
public theorem invertible_of_finite_projective_rankAtStalk_one {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1) :
    Module.Invertible R M := by
  constructor
  apply bijective_of_isLocalized_maximal
    (fun P _ => Localization.AtPrime P ⊗[R] (Module.Dual R M ⊗[R] M))
    (fun P _ => TensorProduct.mk R (Localization.AtPrime P) (Module.Dual R M ⊗[R] M) 1)
    (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap R (Localization.AtPrime P))
    (contractLeft R M)
  intro P hP
  let S := P.primeCompl
  let A := Localization.AtPrime P
  let jT : (Module.Dual R M ⊗[R] M) →ₗ[R] A ⊗[R] (Module.Dual R M ⊗[R] M) :=
    TensorProduct.mk R A _ 1
  let jR : R →ₗ[R] A := Algebra.linearMap R A
  let e := local_eval_equiv h P
  have heq : IsLocalizedModule.map S jT jR (contractLeft R M) =
      e.toLinearMap.restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext S jT jR
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f m =>
      simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply]
      simpa [jT, jR, e, contractLeft_apply] using
        (local_eval_equiv_tmul h P (1 : A) f m).symm
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply] at hx hy ⊢
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  rw [heq]
  exact e.bijective

/-- Contraction on the right: for an invertible module, `M ⊗[R] Mᵛ ≃ₗ[R] R`. -/
private noncomputable def selfDualEquiv (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] [Module.Invertible R M] : M ⊗[R] Module.Dual R M ≃ₗ[R] R :=
  TensorProduct.comm R M (Module.Dual R M) ≪≫ₗ Module.Invertible.linearEquiv R M

/-- **Stacks 0B8I.** For an `R`-module `M`, the following are equivalent: `M` is finite
projective of rank one at every prime, `M` is invertible, and `M` admits a tensor inverse.
Moreover, every tensor inverse of `M` is isomorphic to the linear dual of `M`. -/
@[stacks 0B8I]
public theorem Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse
    (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    List.TFAE [
      Module.Finite R M ∧ Module.Projective R M ∧
        Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1,
      Module.Invertible R M,
      ∃ (N : Type (max u v)) (_ : AddCommGroup N) (_ : Module R N),
        Nonempty (TensorProduct R M N ≃ₗ[R] R)] ∧
      ∀ (N : Type w) [AddCommGroup N] [Module R N],
        Nonempty (TensorProduct R M N ≃ₗ[R] R) →
          Nonempty (N ≃ₗ[R] Module.Dual R M)
    := by
  let A : Prop := Module.Finite R M ∧ Module.Projective R M ∧
    Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1
  let B : Prop := Module.Invertible R M
  let C : Prop := ∃ (N : Type (max u v)) (_ : AddCommGroup N) (_ : Module R N),
    Nonempty (TensorProduct R M N ≃ₗ[R] R)
  have hAB : A ↔ B := by
    constructor
    · rintro ⟨hfin, hproj, hrank⟩
      have : Module.Finite R M := hfin
      have : Module.Projective R M := hproj
      exact invertible_of_finite_projective_rankAtStalk_one hrank
    · intro hinv
      have : Module.Invertible R M := hinv
      refine ⟨inferInstance, inferInstance, ?_⟩
      funext p
      let A := Localization.AtPrime p.asIdeal
      let S := p.asIdeal.primeCompl
      have : Module.Invertible A (LocalizedModule S M) := inferInstance
      have : Module.Free A (LocalizedModule S M) := Module.free_of_flat_of_isLocalRing
      exact Module.Invertible.finrank_eq_one A (LocalizedModule S M)
  have hBC : B ↔ C := by
    constructor
    · intro hinv
      have : Module.Invertible R M := hinv
      exact ⟨Module.Dual R M, inferInstance, inferInstance,
        ⟨selfDualEquiv R M⟩⟩
    · rintro ⟨N, hN, hNM, ⟨e⟩⟩
      let _ : AddCommGroup N := hN
      let _ : Module R N := hNM
      exact Module.Invertible.left e
  constructor
  · apply List.tfae_of_forall (b := B)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hAB
    · exact Iff.rfl
    · exact hBC.symm
  · intro N _ _ ⟨e⟩
    exact ⟨Module.Invertible.linearEquivDual
      (TensorProduct.comm R N M ≪≫ₗ e)⟩

end

/-! ### Invertibility as an equivalence of the module category -/

section

universe u

@[expose] public section

end

end

