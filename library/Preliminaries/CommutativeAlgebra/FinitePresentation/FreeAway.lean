/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FinitePresentation/FreeAway.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Freeness and finite presentation after inverting an element

Let `S` be an `R`-algebra, `M` an `S`-module and `f ∈ R`.

## Main definitions

* `Algebra.IsFinitePresentationFreeAway`: `S_f` is of finite presentation over `R_f`, `M_f` is of
  finite presentation over `S_f`, and both are free over `R_f`.

## Main results

* `Algebra.isFinitePresentationFreeAway_iff`: the condition does not depend on the models of the
  localizations.

## References

* [Stacks Project, Tag 051U](https://stacks.math.columbia.edu/tag/051U)
-/

@[expose] public section

section

namespace DCAG.FinitePresentation.FreeAwayModels

open TensorProduct

section Transport

variable {A B N₁ N₂ : Type*} [CommRing A] [CommRing B] [AddCommGroup N₁] [AddCommGroup N₂]
  [Module A N₁] [Module B N₂]

/-- The image of the `A`-span of `s` under an additive isomorphism `φ` semilinear along
`e : A ≃+* B` lands in the `B`-span of the image of `s`. -/
private theorem mem_span_image {e : A ≃+* B} {φ : N₁ ≃+ N₂}
    (hφ : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x) (s : Set N₁) {x : N₁}
    (hx : x ∈ Submodule.span A s) : φ x ∈ Submodule.span B (φ '' s) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    rw [hφ]
    exact Submodule.smul_mem _ _ hy

/-- Freeness transports along a semilinear isomorphism: if `φ : N₁ ≃+ N₂` satisfies
`φ (a • x) = e a • φ x` for a ring isomorphism `e : A ≃+* B`, then `N₂` is free over `B` as soon
as `N₁` is free over `A`. -/
private theorem free_of_ringEquiv (e : A ≃+* B) (φ : N₁ ≃+ N₂)
    (hφ : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x) [Module.Free A N₁] : Module.Free B N₂ := by
  classical
  set b := Module.Free.chooseBasis A N₁
  refine Module.Free.of_basis (Module.Basis.mk (v := fun i ↦ φ (b i)) ?_ ?_)
  · rw [linearIndependent_iff']
    intro t g hg i hi
    have h0 : ∑ j ∈ t, e.symm (g j) • b j = 0 := by
      apply φ.injective
      rw [map_sum, map_zero]
      simpa [hφ] using hg
    simpa using linearIndependent_iff'.mp b.linearIndependent t (fun j ↦ e.symm (g j)) h0 i hi
  · intro x _
    have h := mem_span_image hφ (Set.range b) (b.mem_span (φ.symm x))
    rwa [← Set.range_comp, φ.apply_symm_apply] at h

private theorem finitePresentation_of_ringEquiv_aux1 {A B N₁ N₂ : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module B N₂] {e : A ≃+* B} {φ : N₁ ≃+ N₂}
    (hφ : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x) {n : ℕ} {s : Fin n → N₁}
    {p : (Fin n →₀ A) →ₗ[A] N₁} (hp : p = Finsupp.linearCombination A s)
    {ψ : (Fin n →₀ A) ≃+ (Fin n →₀ B)} (hψdef : ψ = Finsupp.mapRange.addEquiv e.toAddEquiv)
    {q : (Fin n →₀ B) →ₗ[B] N₂} (hq : q = Finsupp.linearCombination B fun (i : Fin n) ↦ φ (s i)) :
    ∀ x : Fin n →₀ A, q (ψ x) = φ (p x) := by
  classical
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp [hq, hp]
  | add x y hx hy => simp [map_add, hx, hy]
  | single i a => simp [hq, hp, hψdef, Finsupp.mapRange.addEquiv_apply, hφ]

private theorem finitePresentation_of_ringEquiv_aux2 {A B N₁ N₂ : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module B N₂] {e : A ≃+* B} {φ : N₁ ≃+ N₂}
    {n : ℕ} {p : (Fin n →₀ A) →ₗ[A] N₁} {ψ : (Fin n →₀ A) ≃+ (Fin n →₀ B)}
    (hψ : ∀ (a : A) (x : Fin n →₀ A), ψ (a • x) = e a • ψ x) {q : (Fin n →₀ B) →ₗ[B] N₂}
    (hcomm : ∀ x : Fin n →₀ A, q (ψ x) = φ (p x)) {t : Finset (Fin n →₀ A)}
    (ht : Submodule.span A ↑t = p.ker) :
    q.ker ≤ Submodule.span B (⇑ψ '' ↑t) := by
  classical
  intro y hy
  have hx : ψ.symm y ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker]
    apply φ.injective
    rw [map_zero, ← hcomm, ψ.apply_symm_apply]
    exact LinearMap.mem_ker.mp hy
  have := mem_span_image (e := e) hψ (t : Set (Fin n →₀ A)) (ht ▸ hx)
  rwa [ψ.apply_symm_apply] at this

/-- Finite presentation of a module transports along a semilinear isomorphism. -/
private theorem finitePresentation_of_ringEquiv (e : A ≃+* B) (φ : N₁ ≃+ N₂)
    (hφ : ∀ (a : A) (x : N₁), φ (a • x) = e a • φ x) [Module.FinitePresentation A N₁] :
    Module.FinitePresentation B N₂ := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := N₁)
  set p := Finsupp.linearCombination A s with hp
  have hpsurj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, hp, Finsupp.range_linearCombination, hs]
  set ψ : (Fin n →₀ A) ≃+ (Fin n →₀ B) := Finsupp.mapRange.addEquiv e.toAddEquiv with hψdef
  have hψ : ∀ (a : A) (x : Fin n →₀ A), ψ (a • x) = e a • ψ x := by
    intro a x
    ext i
    simp [hψdef, Finsupp.mapRange.addEquiv_apply]
  set q := Finsupp.linearCombination B (fun i ↦ φ (s i)) with hq
  have hcomm : ∀ x : Fin n →₀ A, q (ψ x) = φ (p x) :=
    finitePresentation_of_ringEquiv_aux1 hφ hp hψdef hq
  have hqsurj : Function.Surjective q := fun y ↦ by
    obtain ⟨x, rfl⟩ := (φ.surjective.comp hpsurj) y
    exact ⟨ψ x, hcomm x⟩
  refine Module.finitePresentation_of_surjective q hqsurj ?_
  obtain ⟨t, ht⟩ := Module.FinitePresentation.fg_ker p hpsurj
  refine ⟨t.image ψ, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    have hxk : x ∈ LinearMap.ker p := ht ▸ Submodule.subset_span hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [hcomm x, LinearMap.mem_ker.mp hxk, map_zero]
  · exact finitePresentation_of_ringEquiv_aux2 hψ hcomm ht

/-- Finite presentation of an algebra transports along a pair of ring isomorphisms commuting with
the structure maps. -/
private theorem algebra_finitePresentation_of_ringEquiv {C D : Type*} [CommRing C] [CommRing D]
    [Algebra A C] [Algebra B D] (e : A ≃+* B) (g : C ≃+* D)
    (hg : ∀ a : A, g (algebraMap A C a) = algebraMap B D (e a))
    (H : Algebra.FinitePresentation A C) : Algebra.FinitePresentation B D := by
  have key : (algebraMap B D) =
      (g : C →+* D).comp ((algebraMap A C).comp (e.symm : B →+* A)) := by
    ext b
    simp [hg]
  rw [← RingHom.finitePresentation_algebraMap, key]
  exact (RingHom.FinitePresentation.of_bijective g.bijective).comp
    ((RingHom.finitePresentation_algebraMap.mpr H).comp
      (RingHom.FinitePresentation.of_bijective e.symm.bijective))

end Transport

section Key

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]

private theorem isFinitePresentationFreeAway_transfer_aux {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) {S₁ : Type*} [CommRing S₁] [Algebra S S₁] {M₁ : Type*} [AddCommGroup M₁]
    [Module S M₁] [Module S₁ M₁] [IsScalarTower S S₁ M₁] {S₂ : Type*} [CommRing S₂] [Algebra S S₂]
    [IsLocalization.Away ((algebraMap R S) f) S₂] {M₂ : Type*} [AddCommGroup M₂] [Module S M₂]
    [Module S₂ M₂] [IsScalarTower S S₂ M₂] {eS : S₁ ≃ₐ[S] S₂} {eM : M₁ ≃ₗ[S] M₂} :
    ∀ (x : S₁) (m : M₁), eM (x • m) = eS x • eM m := by
  let : Module S₂ M₁ := Module.compHom M₁ (eS.symm : S₂ →+* S₁)
  have hsmul : ∀ (y : S₂) (m : M₁), y • m = eS.symm y • m := fun _ _ ↦ rfl
  have : IsScalarTower S S₂ M₁ := ⟨fun s y m ↦ by
    rw [hsmul, hsmul, Algebra.smul_def, map_mul, AlgEquiv.commutes, mul_smul, algebraMap_smul]⟩
  have key := (eM.toLinearMap.extendScalarsOfIsLocalization
    (Submonoid.powers (algebraMap R S f)) S₂).map_smul
  intro x m
  have h := key (eS x) m
  rwa [LinearMap.extendScalarsOfIsLocalization_apply',
    LinearMap.extendScalarsOfIsLocalization_apply', hsmul, AlgEquiv.symm_apply_apply] at h

/-- If the four conditions of `Algebra.IsFinitePresentationFreeAway` hold for one choice of the
localizations `R_f`, `S_f` and `M_f`, they hold for every other. -/
private theorem isFinitePresentationFreeAway_transfer (f : R)
    (R₁ : Type*) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away f R₁]
    (S₁ : Type*) [CommRing S₁] [Algebra R S₁] [Algebra S S₁] [Algebra R₁ S₁]
      [IsScalarTower R S S₁] [IsScalarTower R R₁ S₁]
      [IsLocalization.Away (algebraMap R S f) S₁]
    (M₁ : Type*) [AddCommGroup M₁] [Module S M₁] [Module S₁ M₁] [Module R₁ M₁]
      [IsScalarTower S S₁ M₁] [IsScalarTower R₁ S₁ M₁]
    (l₁ : M →ₗ[S] M₁) [IsLocalizedModule (Submonoid.powers (algebraMap R S f)) l₁]
    (R₂ : Type*) [CommRing R₂] [Algebra R R₂] [IsLocalization.Away f R₂]
    (S₂ : Type*) [CommRing S₂] [Algebra R S₂] [Algebra S S₂] [Algebra R₂ S₂]
      [IsScalarTower R S S₂] [IsScalarTower R R₂ S₂]
      [IsLocalization.Away (algebraMap R S f) S₂]
    (M₂ : Type*) [AddCommGroup M₂] [Module S M₂] [Module S₂ M₂] [Module R₂ M₂]
      [IsScalarTower S S₂ M₂] [IsScalarTower R₂ S₂ M₂]
    (l₂ : M →ₗ[S] M₂) [IsLocalizedModule (Submonoid.powers (algebraMap R S f)) l₂]
    (h : Algebra.FinitePresentation R₁ S₁ ∧ Module.FinitePresentation S₁ M₁ ∧
      Module.Free R₁ S₁ ∧ Module.Free R₁ M₁) :
    Algebra.FinitePresentation R₂ S₂ ∧ Module.FinitePresentation S₂ M₂ ∧
      Module.Free R₂ S₂ ∧ Module.Free R₂ M₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  let eR : R₁ ≃ₐ[R] R₂ := IsLocalization.algEquiv (Submonoid.powers f) R₁ R₂
  let eS : S₁ ≃ₐ[S] S₂ := IsLocalization.algEquiv (Submonoid.powers (algebraMap R S f)) S₁ S₂
  let eM : M₁ ≃ₗ[S] M₂ :=
    IsLocalizedModule.linearEquiv (Submonoid.powers (algebraMap R S f)) l₁ l₂
  -- `eS` restricted to the image of `R₁` is `eR`, since an `R`-algebra map out of `R₁` is unique.
  have hcomp : ∀ x : R₁, eS (algebraMap R₁ S₁ x) = algebraMap R₂ S₂ (eR x) := by
    have := IsLocalization.algHom_subsingleton (S := R₁) (P := S₂) (Submonoid.powers f)
    intro x
    simpa using DFunLike.congr_fun (Subsingleton.elim
      ((eS.restrictScalars R).toAlgHom.comp (IsScalarTower.toAlgHom R R₁ S₁))
      ((IsScalarTower.toAlgHom R R₂ S₂).comp eR.toAlgHom)) x
  -- `eM` is semilinear along `eS`, not merely `S`-linear.
  have hM : ∀ (x : S₁) (m : M₁), eM (x • m) = eS x • eM m :=
    isFinitePresentationFreeAway_transfer_aux f
  have hS' : ∀ (a : R₁) (x : S₁), eS (a • x) = eR a • eS x := by
    intro a x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomp]
  have hM' : ∀ (a : R₁) (m : M₁), eM (a • m) = eR a • eM m := by
    intro a m
    rw [← algebraMap_smul S₁ a m, hM, hcomp, algebraMap_smul]
  exact ⟨algebra_finitePresentation_of_ringEquiv eR.toRingEquiv eS.toRingEquiv hcomp h1,
    finitePresentation_of_ringEquiv eS.toRingEquiv eM.toAddEquiv hM,
    free_of_ringEquiv eR.toRingEquiv eS.toRingEquiv.toAddEquiv hS',
    free_of_ringEquiv eR.toRingEquiv eM.toAddEquiv hM'⟩

end Key

end DCAG.FinitePresentation.FreeAwayModels

end

open TensorProduct

namespace Algebra

/-- **Stacks 051U.** Let `R → S` be a ring map, `M` an `S`-module and `f ∈ R`. The `R_f`-algebra
`S_f` and the `S_f`-module `M_f` are of finite presentation, and `S_f` and `M_f` are free over
`R_f`. -/
@[stacks 051U]
def IsFinitePresentationFreeAway (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] (f : R) : Prop :=
  Algebra.FinitePresentation (Localization.Away f)
      (Localization (algebraMapSubmonoid S (Submonoid.powers f))) ∧
    Module.FinitePresentation (Localization (algebraMapSubmonoid S (Submonoid.powers f)))
      (Localization (algebraMapSubmonoid S (Submonoid.powers f)) ⊗[S] M) ∧
    Module.Free (Localization.Away f)
      (Localization (algebraMapSubmonoid S (Submonoid.powers f))) ∧
    Module.Free (Localization.Away f)
      (Localization (algebraMapSubmonoid S (Submonoid.powers f)) ⊗[S] M)

open DCAG.FinitePresentation.FreeAwayModels in
/-- `Algebra.IsFinitePresentationFreeAway` may be tested on any models of the localizations. -/
theorem isFinitePresentationFreeAway_iff {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module S M] (f : R)
    (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf]
    (Sf : Type*) [CommRing Sf] [Algebra R Sf] [Algebra S Sf] [Algebra Rf Sf]
      [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
      [IsLocalization.Away (algebraMap R S f) Sf]
    (Mf : Type*) [AddCommGroup Mf] [Module S Mf] [Module Sf Mf] [Module Rf Mf]
      [IsScalarTower S Sf Mf] [IsScalarTower Rf Sf Mf]
    (l : M →ₗ[S] Mf) [IsLocalizedModule (Submonoid.powers (algebraMap R S f)) l] :
    IsFinitePresentationFreeAway R S M f ↔
      Algebra.FinitePresentation Rf Sf ∧ Module.FinitePresentation Sf Mf ∧
        Module.Free Rf Sf ∧ Module.Free Rf Mf := by
  have hTS : IsLocalization (Submonoid.powers (algebraMap R S f))
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers f))) := by
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have hLM : IsLocalizedModule (Submonoid.powers (algebraMap R S f))
      (TensorProduct.mk S
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers f))) M 1) := by
    rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers (algebraMap R S f))
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers f)))]
    exact TensorProduct.isBaseChange S M _
  exact ⟨isFinitePresentationFreeAway_transfer f _ _ _ (TensorProduct.mk S _ M 1) Rf Sf Mf l,
    isFinitePresentationFreeAway_transfer f Rf Sf Mf l _ _ _ (TensorProduct.mk S _ M 1)⟩

end Algebra
