/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/DualizingModulesQuasi/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.LimitsOfSchemes.Chart

/-!
# Base change of relative dualizing modules

Let `A → B' → B` be a finite-open factorization and `A → A₁` a ring map. Then
`A₁ → A₁ ⊗_A B' → A₁ ⊗_A B` is a finite-open factorization, and there is a canonical map
`ω_{B/A} ⟶ ω_{A₁ ⊗_A B/A₁}`.

## Main definitions

* `DCAG.Discriminant.FiniteOpenFactorization.baseChange`: the base change of a finite-open
  factorization.
* `DCAG.Discriminant.dualizingModule.baseChange`: the base change map of relative dualizing modules.
* `DCAG.Discriminant.dualizingModule.ofDual`: the map `Hom_A(B', A) ⟶ ω_{B/A}`.
* `DCAG.Discriminant.dualizingModule.dualBaseChangeRestrictScalars`: the base change map
  `Module.Dual R M → Module.Dual S (S ⊗[R] M)`, as an `M`-linear map.

## Main results

* `DCAG.Discriminant.FiniteOpenFactorization.baseChange_isOpenEmbedding`: the base-changed
  factorization still induces an open embedding on prime spectra.
* `DCAG.Discriminant.FiniteOpenFactorization.baseChange_awayMap_bijective`: the away localizations
  of the base-changed factorization over basic opens inside the image are bijective.
* `DCAG.Discriminant.dualizingModule.baseChange_tmul`: on a pure tensor, the relative-dualizing base
  change map extends the dual functional and sends the coefficient to its scalar extension.
* `DCAG.Discriminant.dualizingModule.dual_baseChange_isBaseChange_of_flat_finitePresentation`: for a
  finitely presented `R`-module `M` and a flat `R`-algebra `S`, the dual `Module.Dual S (S ⊗[R] M)`
  is the base change of `Module.Dual R M` along `Module.Dual.baseChange`.
* `DCAG.Discriminant.dualizingModule.dual_baseChange_isBaseChange_overTensor`: for a flat
  `R`-algebra `S` and an `R`-algebra `M` finitely presented as an `R`-module,
  `Module.Dual S (S ⊗[R] M)` is the base change of `Module.Dual R M` along `M → S ⊗[R] M`, via
  `dualBaseChangeRestrictScalars`.
* `DCAG.Discriminant.dualizingModule.isBaseChange_baseChange`: if `Hom_A(B', A)` commutes with a
  base change, then so does the relative dualizing module.

## References

* [Stacks Project, Tag 0BVB](https://stacks.math.columbia.edu/tag/0BVB)
-/

@[expose] public section

open scoped TensorProduct
open Topology

universe u v w x

/-- Let `T` be a pushout of `R → S` and `R → M`. If an `M`-linear map to a `T`-module is a base
change along `R → S`, then it is one along `M → T`. -/
theorem IsBaseChange.of_isPushout {R S M T : Type*} [CommRing R] [CommRing S] [CommRing M]
    [CommRing T] [Algebra R S] [Algebra R M] [Algebra S T] [Algebra M T] [Algebra R T]
    [IsScalarTower R S T] [IsScalarTower R M T] [Algebra.IsPushout R S M T]
    {N P : Type*} [AddCommGroup N] [Module R N] [Module M N] [IsScalarTower R M N]
    [AddCommGroup P] [Module S P] [Module R P] [Module M P] [Module T P] [IsScalarTower S T P]
    [IsScalarTower M T P] [IsScalarTower R S P] [IsScalarTower R M P] {f : N →ₗ[M] P}
    (h : IsBaseChange S (f.restrictScalars R)) : IsBaseChange T f := by
  let e := Algebra.IsPushout.cancelBaseChange R S M T N
  let l₁ := TensorProduct.lift
    (((Algebra.linearMap T (Module.End T (N →ₗ[M] P))).flip f).restrictScalars M)
  let l₂ := TensorProduct.lift
    (((Algebra.linearMap S (Module.End S (N →ₗ[R] P))).flip (f.restrictScalars R)).restrictScalars
    R)
  have key (z : S ⊗[R] N) : l₁ (e.symm z) = l₂ z := by
    induction z with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul s n => simp [e, l₁, l₂]
  have hl : Function.Bijective l₂ := h
  exact (Function.Bijective.of_comp_iff l₁ e.symm.bijective).mp (by
    rwa [show l₁ ∘ e.symm = l₂ from funext key])

namespace DCAG.Discriminant

namespace FiniteOpenFactorization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- If `φ : C → B` is bijective after inverting `c`, then `A₁ ⊗ φ` is injective after inverting
`1 ⊗ c`. -/
private theorem awayMap_tensorProductMap_injective {A C B : Type*} [CommRing A] [CommRing C]
    [CommRing B] [Algebra A C] [Algebra A B] (φ : C →ₐ[A] B) (A₁ : Type*) [CommRing A₁]
    [Algebra A A₁] (c : C)
    (h : Function.Bijective (Localization.awayMap φ.toRingHom c)) :
    Function.Injective (Localization.awayMap
      (Algebra.TensorProduct.map (AlgHom.id A A₁) φ).toRingHom ((1 : A₁) ⊗ₜ[A] c)) := by
  refine Localization.awayMap_injective_iff.mpr fun x hx ↦ ?_
  let ψ : Localization.Away c →ₐ[A] Localization.Away (φ c) := Localization.awayMapₐ φ c
  let α := Algebra.TensorProduct.map (AlgHom.id A A₁)
    (IsScalarTower.toAlgHom A C (Localization.Away c))
  have h₁ : (Algebra.TensorProduct.map (AlgHom.id A A₁) ψ).comp α =
      (Algebra.TensorProduct.map (AlgHom.id A A₁)
        (IsScalarTower.toAlgHom A B (Localization.Away (φ c)))).comp
          (Algebra.TensorProduct.map (AlgHom.id A A₁) φ) := by
    ext y
    · simp [α]
    · simp [α, ψ, IsLocalization.Away.mapₐ, IsLocalization.Away.map]
  have h₂ (y : A₁ ⊗[A] C) : IsLocalization.Away.tensorProductEquivTMulRight A A₁ c
      (Localization.Away c) (α y) = algebraMap _ (Localization.Away ((1 : A₁) ⊗ₜ[A] c)) y := by
    induction y with
    | tmul a b => exact IsLocalization.Away.tensorProductEquivTMulRight_tmul (A := C) c _ a b
    | add y z hy hz => simp only [map_add, hy, hz]
  have h₃ : α x = 0 := (Algebra.TensorProduct.congr (AlgEquiv.refl : A₁ ≃ₐ[A] A₁)
    (AlgEquiv.ofBijective ψ h)).injective <| by
      rw [map_zero]
      exact (DFunLike.congr_fun h₁ x).trans ((congrArg _ hx).trans (map_zero _))
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
    (S := Localization.Away ((1 : A₁) ⊗ₜ[A] c)) ((1 : A₁) ⊗ₜ[A] c)
    (show algebraMap _ _ x = algebraMap _ _ 0 by rw [← h₂, h₃, map_zero, map_zero])
  exact ⟨n, hn.trans (mul_zero _)⟩

/-- If `φ : C → B` is surjective after inverting `c`, then `A₁ ⊗ φ` is surjective after inverting
`1 ⊗ c`. -/
private theorem awayMap_tensorProductMap_surjective {A C B : Type*} [CommRing A] [CommRing C]
    [CommRing B] [Algebra A C] [Algebra A B] (φ : C →ₐ[A] B) (A₁ : Type*) [CommRing A₁]
    [Algebra A A₁] (c : C)
    (h : Function.Surjective (Localization.awayMap φ.toRingHom c)) :
    Function.Surjective (Localization.awayMap
      (Algebra.TensorProduct.map (AlgHom.id A A₁) φ).toRingHom ((1 : A₁) ⊗ₜ[A] c)) := by
  refine Localization.awayMap_surjective_iff.mpr fun x ↦ ?_
  induction x with
  | tmul a b =>
    obtain ⟨d, m, hd⟩ := Localization.awayMap_surjective_iff.mp h b
    refine ⟨a ⊗ₜ d, m, ?_⟩
    change _ ⊗ₜ φ d = (_ ⊗ₜ φ c) ^ m * _
    rw [show φ d = φ c ^ m * b from hd]
    simp [Algebra.TensorProduct.tmul_pow]
  | add x y hx hy =>
    obtain ⟨d, m, hd⟩ := hx
    obtain ⟨e, n, he⟩ := hy
    refine ⟨(1 ⊗ₜ c) ^ n * d + (1 ⊗ₜ c) ^ m * e, m + n, ?_⟩
    simp only [map_add, map_mul, map_pow, hd, he]
    ring

/-- The algebra structure making `A₁ ⊗[A] B` an algebra over `A₁ ⊗[A] B'`. -/
@[instance_reducible] noncomputable def baseChangeAlgebra
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    Algebra (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B) :=
  (Algebra.TensorProduct.map (AlgHom.id A A₁)
    (IsScalarTower.toAlgHom A F.middle B)).toRingHom.toAlgebra

/-- Every prime of `A₁ ⊗[A] B` avoids some `1 ⊗ c` with bijective away localization map. -/
private theorem baseChange_exists_awayMap_bijective
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI := baseChangeAlgebra F A₁
    ∀ q : PrimeSpectrum (A₁ ⊗[A] B), ∃ g : A₁ ⊗[A] F.middle,
      algebraMap (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B) g ∉ q.asIdeal ∧
        Function.Bijective (Localization.awayMap
          (algebraMap (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B)) g) := by
  intro q
  let j : B →+* A₁ ⊗[A] B := Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hc, hbasic⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show PrimeSpectrum.comap (algebraMap F.middle B) (PrimeSpectrum.comap j q) ∈ Set.range _ from
        ⟨_, rfl⟩) F.isOpenEmbedding_comap.isOpen_range
  have h := F.awayMap_bijective c hbasic
  let φ := IsScalarTower.toAlgHom A F.middle B
  exact ⟨1 ⊗ₜ c, hc, ⟨awayMap_tensorProductMap_injective φ A₁ c h,
    awayMap_tensorProductMap_surjective φ A₁ c h.2⟩⟩

/-- The base-changed factorization still induces an open embedding on prime spectra. -/
theorem baseChange_isOpenEmbedding
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI := baseChangeAlgebra F A₁
    IsOpenEmbedding (PrimeSpectrum.comap
      (algebraMap (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B))) :=
  isOpenEmbedding_comap_of_forall_exists_awayMap_bijective _
    (baseChange_exists_awayMap_bijective F A₁)

/-- Let `f : R →+* S` be a ring map such that every prime of `S` avoids `f c` for some `c : R` with
`Localization.awayMap f c` bijective. If `D(g) ⊆ Spec R` lies in the image of `Spec S → Spec R`,
then `Localization.awayMap f g` is injective. -/
theorem awayMap_injective_of_basicOpen_subset_range_of_local_data
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : R)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap f))
    (H : ∀ q : PrimeSpectrum S, ∃ c : R, f c ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap f c)) :
    Function.Injective (Localization.awayMap f g) := by
  refine Localization.awayMap_injective_iff.mpr fun a ha ↦ ?_
  suffices g ∈ (Ideal.torsionOf R R a).radical by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, (Ideal.mem_torsionOf_iff a _).mp hn⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hIp, hp⟩
  by_contra hgp
  obtain ⟨q, hq⟩ := hg (show (⟨p, hp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g from hgp)
  obtain ⟨c, hc, hcb⟩ := H q
  obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp hcb.1 a ha
  exact hc (show c ∈ (PrimeSpectrum.comap f q).asIdeal from
    hq ▸ hp.mem_of_pow_mem n (hIp ((Ideal.mem_torsionOf_iff a _).mpr hn)))

/-- Let `f : R →+* S` be a ring map such that every prime of `S` avoids `f c` for some `c : R` with
`Localization.awayMap f c` bijective. If `D(g) ⊆ Spec R` lies in the image of `Spec S → Spec R`,
then `Localization.awayMap f g` is bijective. -/
theorem awayMap_bijective_of_basicOpen_subset_range_of_local_data
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (H : ∀ q : PrimeSpectrum S, ∃ c : R, f c ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap f c))
    (g : R) (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap f)) :
    Function.Bijective (Localization.awayMap f g) := by
  refine ⟨awayMap_injective_of_basicOpen_subset_range_of_local_data f g hg H,
    Localization.awayMap_surjective_iff.mpr fun b ↦ ?_⟩
  let := f.toAlgebra
  let I : Ideal R := (LinearMap.range (Algebra.linearMap R S)).comap
    (LinearMap.toSpanSingleton R S b)
  have hI (r : R) : r ∈ I ↔ ∃ a, f a = f r * b := Iff.rfl
  suffices g ∈ I.radical by
    obtain ⟨n, hn⟩ := this
    obtain ⟨a, ha⟩ := (hI _).mp hn
    exact ⟨a, n, by rw [ha, map_pow]⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hIp, hp⟩
  by_contra hgp
  obtain ⟨q, hq⟩ := hg (show (⟨p, hp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g from hgp)
  obtain ⟨c, hc, hcb⟩ := H q
  obtain ⟨a, n, ha⟩ := Localization.awayMap_surjective_iff.mp hcb.2 b
  exact hc (show c ∈ (PrimeSpectrum.comap f q).asIdeal from
    hq ▸ hp.mem_of_pow_mem n (hIp ((hI _).mpr ⟨a, by rw [ha, map_pow]⟩)))

/-- The away localizations of the base-changed factorization over basic opens inside the image are
bijective. -/
theorem baseChange_awayMap_bijective
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI := baseChangeAlgebra F A₁
    ∀ (g : A₁ ⊗[A] F.middle)
      (_ : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (A₁ ⊗[A] F.middle))) ⊆
        Set.range (PrimeSpectrum.comap
          (algebraMap (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B)))),
      Function.Bijective (Localization.awayMap
        (algebraMap (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B)) g) :=
  awayMap_bijective_of_basicOpen_subset_range_of_local_data _
    (baseChange_exists_awayMap_bijective F A₁)

/-- The base change of a finite-open factorization is compatible with the scalar tower. -/
theorem baseChange_scalarTower
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI := baseChangeAlgebra F A₁
    IsScalarTower A₁ (A₁ ⊗[A] F.middle) (A₁ ⊗[A] B) := by
  let _ := baseChangeAlgebra F A₁
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change (a ⊗ₜ[A] (1 : B)) =
    (Algebra.TensorProduct.map (AlgHom.id A A₁)
      (IsScalarTower.toAlgHom A F.middle B)) (a ⊗ₜ[A] (1 : F.middle))
  simp [Algebra.TensorProduct.map_tmul]

/-- Scalar extension of a finite-open factorization. -/
noncomputable def baseChange (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    FiniteOpenFactorization.{x, max x v, max x w} A₁ (A₁ ⊗[A] B) where
  middle := A₁ ⊗[A] F.middle
  commRingMiddle := inferInstance
  algebraMiddle := inferInstance
  algebraTarget := baseChangeAlgebra F A₁
  scalarTower := baseChange_scalarTower F A₁
  finite_middle := Module.Finite.base_change A A₁ F.middle
  isOpenEmbedding_comap := baseChange_isOpenEmbedding F A₁
  awayMap_bijective := baseChange_awayMap_bijective F A₁

/-- The intermediate algebra of the base-changed factorization is the scalar extension of the
original intermediate algebra. -/
@[simp]
lemma baseChange_middle (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    (baseChange F A₁).middle = A₁ ⊗[A] F.middle := rfl

end FiniteOpenFactorization

namespace dualizingModule

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

private theorem dualBaseChange_middle_smul
    {A : Type u} {C : Type w} {A₁ : Type x}
    [CommRing A] [CommRing C] [CommRing A₁] [Algebra A C] [Algebra A A₁]
    (f : Module.Dual A C) (c : C) :
    letI := algebraDualModule A C
    letI := algebraDualModule A₁ (A₁ ⊗[A] C)
    letI : Algebra C (A₁ ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    letI : Module C (Module.Dual A₁ (A₁ ⊗[A] C)) :=
      Module.compHom _ (algebraMap C (A₁ ⊗[A] C))
    (c • f).baseChange A₁ = c • f.baseChange A₁ := by
  let _ := algebraDualModule A C
  let _ := algebraDualModule A₁ (A₁ ⊗[A] C)
  let _ : Algebra C (A₁ ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  let _ : Module C (Module.Dual A₁ (A₁ ⊗[A] C)) :=
    Module.compHom _ (algebraMap C (A₁ ⊗[A] C))
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a₁ c' =>
      change f (c * c') • a₁ =
        (f.baseChange A₁) (((1 : A₁) ⊗ₜ[A] c) * (a₁ ⊗ₜ[A] c'))
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp [Module.Dual.baseChange_apply_tmul]

/-- The canonical base change map on relative dualizing modules, computed using a chosen finite-open
factorization. -/
@[stacks 0BVB "the base change map"]
noncomputable def baseChange (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Module B
        (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
    dualizingModule F →ₗ[B]
      dualizingModule (FiniteOpenFactorization.baseChange F A₁) := by
  let F₁ := FiniteOpenFactorization.baseChange F A₁
  let C₁ := F₁.middle
  let B₁ := A₁ ⊗[A] B
  let _ := algebraDualModule A F.middle
  let _ := algebraDualModule A₁ C₁
  let : Algebra F.middle C₁ := Algebra.TensorProduct.rightAlgebra
  let : Module F.middle (Module.Dual A₁ C₁) :=
    Module.compHom _ (algebraMap F.middle C₁)
  let : Module F.middle (dualizingModule F) := TensorProduct.leftModule
  let : Module B (dualizingModule F) := by
    unfold dualizingModule
    let _ := algebraDualModule A F.middle
    let : Module B (B ⊗[F.middle] Module.Dual A F.middle) := TensorProduct.leftModule
    exact (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.module B
  let : Module B (Module.Dual A F.middle ⊗[F.middle] B) :=
    (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.module B
  let : Module C₁ B₁ := Module.compHom _ (algebraMap C₁ B₁)
  let : Algebra B B₁ := Algebra.TensorProduct.rightAlgebra
  let : Module B (dualizingModule F₁) := Module.compHom _ (algebraMap B B₁)
  let : Module C₁ (dualizingModule F₁) :=
    TensorProduct.leftModule
  let : Module F.middle (dualizingModule F₁) :=
    Module.compHom _ (algebraMap F.middle C₁)
  let dualMap : Module.Dual A F.middle →ₗ[F.middle] Module.Dual A₁ C₁ := {
    toFun := fun f ↦ f.baseChange A₁
    map_add' := by intro f g; exact (Module.Dual.baseChange A₁).map_add f g
    map_smul' := by intro c f; exact dualBaseChange_middle_smul f c }
  let bim : Module.Dual A F.middle →ₗ[F.middle] B →ₗ[F.middle] dualizingModule F₁ := {
    toFun := fun f ↦ {
      toFun := fun b ↦
        dualizingModule.tmul F₁ (dualMap f)
          ((1 : A₁) ⊗ₜ[A] b)
      map_add' := by
        intro b b'
        change dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] (b + b')) =
          dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b) +
            dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b')
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
      map_smul' := by
        intro c b
        change dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] (c • b)) =
          (algebraMap F.middle C₁ c) •
            (dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b))
        rw [show c • b = algebraMap F.middle B c * b from Algebra.smul_def _ _]
        have hC : algebraMap C₁ B₁ (algebraMap F.middle C₁ c) =
            (1 : A₁) ⊗ₜ[A] (algebraMap F.middle B) c := by
          change (Algebra.TensorProduct.map (AlgHom.id A A₁)
            (IsScalarTower.toAlgHom A F.middle B)) ((1 : A₁) ⊗ₜ[A] c) = _
          simp [Algebra.TensorProduct.map_tmul]
        have hcoeff : ((1 : A₁) ⊗ₜ[A] ((algebraMap F.middle B) c * b)) =
            algebraMap C₁ B₁ (algebraMap F.middle C₁ c) * ((1 : A₁) ⊗ₜ[A] b) := by
          calc
            (1 : A₁) ⊗ₜ[A] ((algebraMap F.middle B) c * b) =
                ((1 : A₁) ⊗ₜ[A] (algebraMap F.middle B) c) * ((1 : A₁) ⊗ₜ[A] b) := by
                  rw [Algebra.TensorProduct.tmul_mul_tmul]
                  simp
            _ = algebraMap C₁ B₁ (algebraMap F.middle C₁ c) *
                ((1 : A₁) ⊗ₜ[A] b) := by rw [hC]
        rw [hcoeff]
        change dualMap f ⊗ₜ[C₁]
            ((algebraMap F.middle C₁ c) • ((1 : A₁) ⊗ₜ[A] b)) =
          (algebraMap F.middle C₁ c) •
            (dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b))
        exact TensorProduct.tmul_smul _ _ _ }
    map_add' := by
      intro f g
      ext b
      change dualMap (f + g) ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b) =
        dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b) +
          dualMap g ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b)
      rw [dualMap.map_add]
      exact TensorProduct.add_tmul _ _ _
    map_smul' := by
      intro c f
      ext b
      change dualMap (c • f) ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b) =
        (algebraMap F.middle C₁ c) •
          (dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] b))
      rw [dualMap.map_smul]
      exact TensorProduct.smul_tmul' (R := C₁) (R' := C₁)
        (M := Module.Dual A₁ C₁) (N := B₁)
        (algebraMap F.middle C₁ c) (dualMap f) ((1 : A₁) ⊗ₜ[A] b) }
  let l : Module.Dual A F.middle ⊗[F.middle] B →ₗ[F.middle] dualizingModule F₁ :=
    TensorProduct.lift bim
  refine {
    toFun := l
    map_add' := l.map_add
    map_smul' := ?_ }
  intro b z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      change l (b • (x + y)) = b • l (x + y)
      calc
        l (b • (x + y)) = l (b • x + b • y) := by rw [smul_add]
        _ = l (b • x) + l (b • y) := l.map_add _ _
        _ = b • l x + b • l y := congrArg₂ (· + ·) hx hy
        _ = b • l (x + y) :=
          (smul_add b (l x) (l y)).symm.trans
            (congrArg (fun z ↦ b • z) (l.map_add x y).symm)
  | tmul f b' =>
      change l (b • (f ⊗ₜ[F.middle] b')) = b • l (f ⊗ₜ[F.middle] b')
      have hs : b • (f ⊗ₜ[F.middle] b') = f ⊗ₜ[F.middle] (b * b') := by
        apply (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.injective
        change b • (b' ⊗ₜ[F.middle] f) = (b * b') ⊗ₜ[F.middle] f
        simp [TensorProduct.smul_tmul']
      rw [hs]
      change dualizingModule.tmul F₁ (dualMap f)
          ((1 : A₁) ⊗ₜ[A] (b * b')) =
        b • dualizingModule.tmul F₁ (dualMap f) ((1 : A₁) ⊗ₜ[A] b')
      change dualizingModule.tmul F₁ (dualMap f)
          ((1 : A₁) ⊗ₜ[A] (b * b')) =
        (algebraMap B B₁ b) •
          dualizingModule.tmul F₁ (dualMap f) ((1 : A₁) ⊗ₜ[A] b')
      rw [dualizingModule.smul_tmul]
      change dualMap f ⊗ₜ[C₁] ((1 : A₁) ⊗ₜ[A] (b * b')) =
        dualMap f ⊗ₜ[C₁]
          ((algebraMap B B₁ b) * ((1 : A₁) ⊗ₜ[A] b'))
      have hb : algebraMap B B₁ b = (1 : A₁) ⊗ₜ[A] b := rfl
      rw [hb, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [one_mul]

/-- On a pure tensor, the relative-dualizing base change map extends the dual functional and sends
the coefficient to its scalar extension. -/
@[stacks 0BVB "pure tensor formula"]
theorem baseChange_tmul (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (f : Module.Dual A F.middle) (b : B) :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Module B
        (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
    baseChange F A₁ (dualizingModule.tmul F f b) =
      dualizingModule.tmul (FiniteOpenFactorization.baseChange F A₁)
        (f.baseChange A₁) (1 ⊗ₜ[A] b) :=
  rfl

/-- For a finitely presented `R`-module `M` and a flat `R`-algebra `S`, the dual
`Module.Dual S (S ⊗[R] M)` is the base change of `Module.Dual R M` along
`Module.Dual.baseChange`. -/
lemma dual_baseChange_isBaseChange_of_flat_finitePresentation
    {R : Type u} {M : Type v} {S : Type x}
    [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    [Module.FinitePresentation R M] :
    IsBaseChange S (Module.Dual.baseChange S :
      Module.Dual R M →ₗ[R] Module.Dual S (S ⊗[R] M)) := by
  let h := Module.FinitePresentation.isBaseChange_map R M R S
  let e : S ⊗[R] Module.Dual R M ≃ₗ[S]
      Module.Dual S (S ⊗[R] M) :=
    h.equiv.trans (LinearEquiv.arrowCongr (LinearEquiv.refl S (S ⊗[R] M))
      (TensorProduct.AlgebraTensorModule.rid R S S))
  refine IsBaseChange.of_equiv e ?_
  intro f
  change e (1 ⊗ₜ[R] f) = Module.Dual.baseChange S f
  simp only [e, LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  ext x
  simp [Module.Dual.baseChange, LinearEquiv.arrowCongr_apply]

section FlatFinitePresentationDualBaseChange

variable {R : Type u} {M : Type v} {S : Type x}
  [CommRing R] [CommRing M] [Algebra R M]
  [CommRing S] [Algebra R S]

/-- The `S`-algebra structure on `S ⊗[R] M` through the left factor. -/
local instance : Algebra S (S ⊗[R] M) := Algebra.TensorProduct.leftAlgebra
/-- The `M`-algebra structure on `S ⊗[R] M` through the right factor. -/
local instance : Algebra M (S ⊗[R] M) := Algebra.TensorProduct.rightAlgebra
/-- The `R`-algebra structure on `S ⊗[R] M` through the left factor. -/
local instance : Algebra R (S ⊗[R] M) := Algebra.TensorProduct.leftAlgebra
/-- The scalar tower `R → M → S ⊗[R] M`. -/
local instance : IsScalarTower R M (S ⊗[R] M) := Algebra.TensorProduct.right_isScalarTower
/-- The `M`-module structure on `Module.Dual R M` given by `(m • f) x = f (m * x)`. -/
local instance : Module M (Module.Dual R M) := algebraDualModule R M
/-- The scalar tower `R → M → Module.Dual R M`. -/
local instance : IsScalarTower R M (Module.Dual R M) :=
  IsScalarTower.of_algebraMap_smul (by
    intro r f
    ext m
    change f ((algebraMap R M r) * m) = r * f m
    rw [← Algebra.smul_def]
    simp)
/-- The `S ⊗[R] M`-module structure on `Module.Dual S (S ⊗[R] M)` given by
`(t • g) x = g (t * x)`. -/
local instance : Module (S ⊗[R] M) (Module.Dual S (S ⊗[R] M)) :=
  algebraDualModule S (S ⊗[R] M)
/-- The `M`-module structure on `Module.Dual S (S ⊗[R] M)` by restriction of scalars along
`M → S ⊗[R] M`. -/
local instance : Module M (Module.Dual S (S ⊗[R] M)) :=
  Module.compHom _ (algebraMap M (S ⊗[R] M))
/-- The scalar tower `M → S ⊗[R] M → Module.Dual S (S ⊗[R] M)`. -/
local instance : IsScalarTower M (S ⊗[R] M) (Module.Dual S (S ⊗[R] M)) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
/-- The scalar tower `S → S ⊗[R] M → Module.Dual S (S ⊗[R] M)`. -/
private local instance : IsScalarTower S (S ⊗[R] M) (Module.Dual S (S ⊗[R] M)) :=
  IsScalarTower.of_algebraMap_smul fun s f ↦ LinearMap.ext fun z ↦ by
    change f (algebraMap S (S ⊗[R] M) s * z) = s • f z
    rw [← Algebra.smul_def, map_smul]
/-- The scalar tower `R → M → Module.Dual S (S ⊗[R] M)`. -/
private local instance : IsScalarTower R M (Module.Dual S (S ⊗[R] M)) :=
  IsScalarTower.of_algebraMap_smul fun r f ↦ LinearMap.ext fun z ↦ by
    change f (algebraMap M (S ⊗[R] M) (algebraMap R M r) * z) = r • f z
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
/-- The square `R → S, M → S ⊗[R] M` is a pushout, with the factors in this order. -/
local instance : Algebra.IsPushout R S M (S ⊗[R] M) := Algebra.IsPushout.symm inferInstance

/-- `Module.Dual.baseChange S` is `M`-linear: `(m • f).baseChange S = m • f.baseChange S`. -/
lemma dual_baseChange_smul (m : M) (f : Module.Dual R M) :
    Module.Dual.baseChange S (m • f) = m • Module.Dual.baseChange S f := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp [hz, hz']
  | tmul s m' =>
    change f (m * m') • s =
      Module.Dual.baseChange S f
        (algebraMap M (S ⊗[R] M) m * (s ⊗ₜ[R] m'))
    rw [Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul]
    simp

/-- The base change map `Module.Dual R M → Module.Dual S (S ⊗[R] M)`, as an `M`-linear map. -/
def dualBaseChangeRestrictScalars :
    Module.Dual R M →ₗ[M] Module.Dual S (S ⊗[R] M) where
  toFun := Module.Dual.baseChange S
  map_add' := by intro f g; exact (Module.Dual.baseChange S).map_add f g
  map_smul' := by intro m f; exact dual_baseChange_smul m f

/-- If `Module.Dual S (S ⊗[R] M)` is the base change of `Module.Dual R M` along `R → S`, then it is
also the base change of `Module.Dual R M` along `M → S ⊗[R] M`. -/
lemma dual_baseChange_isBaseChange_overTensor_of_isBaseChange
    (h : IsBaseChange S (Module.Dual.baseChange S :
      Module.Dual R M →ₗ[R] Module.Dual S (S ⊗[R] M))) :
    IsBaseChange (S ⊗[R] M)
      (dualBaseChangeRestrictScalars (R := R) (M := M) (S := S)) :=
  IsBaseChange.of_isPushout (R := R) (S := S) h

/-- For a flat `R`-algebra `S` and an `R`-algebra `M` finitely presented as an `R`-module,
`Module.Dual S (S ⊗[R] M)` is the base change of `Module.Dual R M` along `M → S ⊗[R] M`, via
`dualBaseChangeRestrictScalars`. -/
lemma dual_baseChange_isBaseChange_overTensor
    [Module.Flat R S] [Module.FinitePresentation R M] :
    IsBaseChange (S ⊗[R] M)
      (dualBaseChangeRestrictScalars (R := R) (M := M) (S := S)) :=
  dual_baseChange_isBaseChange_overTensor_of_isBaseChange
    (dual_baseChange_isBaseChange_of_flat_finitePresentation (R := R) (M := M) (S := S))

end FlatFinitePresentationDualBaseChange

section OfDual

attribute [local instance] algebraDualModule

/-- The module structure of the relative dualizing module over the intermediate algebra. -/
local instance (F : FiniteOpenFactorization.{u, v, w} A B) :
    Module F.middle (dualizingModule F) :=
  Module.compHom _ (algebraMap F.middle B)

/-- The intermediate algebra, the target and the relative dualizing module form a scalar tower. -/
local instance (F : FiniteOpenFactorization.{u, v, w} A B) :
    IsScalarTower F.middle B (dualizingModule F) :=
  .of_compHom F.middle B _

/-- The map `Hom_A(B', A) ⟶ ω_{B/A}`, `f ↦ f ⊗ 1`. -/
noncomputable def ofDual (F : FiniteOpenFactorization.{u, v, w} A B) :
    Module.Dual A F.middle →ₗ[F.middle] dualizingModule F where
  toFun f := tmul F f 1
  map_add' f g := TensorProduct.add_tmul f g (1 : B)
  map_smul' c f := by
    change (c • f) ⊗ₜ[F.middle] (1 : B) = algebraMap F.middle B c • tmul F f 1
    rw [smul_tmul, TensorProduct.smul_tmul, Algebra.smul_def, tmul]

/-- The relative dualizing module is the base change of `Hom_A(B', A)` along `B' → B`. -/
theorem isBaseChange_ofDual (F : FiniteOpenFactorization.{u, v, w} A B) :
    IsBaseChange B (ofDual F) :=
  .of_equiv ((TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.linearEquiv B).symm
    fun _ ↦ rfl

/-- If the dual of the intermediate algebra commutes with the base change `A → A₁`, then so does the
relative dualizing module. -/
theorem isBaseChange_baseChange (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    (h : IsBaseChange A₁ (Module.Dual.baseChange A₁ :
      Module.Dual A F.middle →ₗ[A] Module.Dual A₁ (A₁ ⊗[A] F.middle))) :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Module B (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
    letI : IsScalarTower B (A₁ ⊗[A] B)
        (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
    IsBaseChange (A₁ ⊗[A] B) (baseChange F A₁) := by
  let F₁ := F.baseChange A₁
  let B₁ := A₁ ⊗[A] B
  let : Algebra F.middle F₁.middle := Algebra.TensorProduct.rightAlgebra
  let : Algebra B B₁ := Algebra.TensorProduct.rightAlgebra
  let : Algebra F.middle B₁ := Algebra.compHom _ (algebraMap F.middle B)
  have : IsScalarTower F.middle B B₁ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F.middle F₁.middle B₁ := .of_algebraMap_eq fun c ↦
    (Algebra.TensorProduct.map_tmul (AlgHom.id A A₁) (IsScalarTower.toAlgHom A F.middle B) 1 c).symm
  let : Module F.middle (Module.Dual A₁ F₁.middle) :=
    Module.compHom _ (algebraMap F.middle F₁.middle)
  have : IsScalarTower F.middle F₁.middle (Module.Dual A₁ F₁.middle) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module B (dualizingModule F₁) := Module.compHom _ (algebraMap B B₁)
  have : IsScalarTower B B₁ (dualizingModule F₁) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module F.middle (dualizingModule F₁) := Module.compHom _ (algebraMap F.middle B₁)
  have : IsScalarTower F.middle B₁ (dualizingModule F₁) := .of_compHom F.middle B₁ _
  have : IsScalarTower F.middle F₁.middle (dualizingModule F₁) := .of_algebraMap_smul fun c z ↦ by
    change algebraMap F₁.middle B₁ (algebraMap F.middle F₁.middle c) • z = algebraMap F.middle B₁ c
      • z
    rw [← IsScalarTower.algebraMap_apply]
  have : IsScalarTower F.middle B (dualizingModule F₁) := .of_algebraMap_smul fun _ _ ↦ rfl
  let δ : Module.Dual A F.middle →ₗ[F.middle] Module.Dual A₁ F₁.middle :=
    dualBaseChangeRestrictScalars (R := A) (M := F.middle) (S := A₁)
  have h₁ : IsBaseChange F₁.middle δ := dual_baseChange_isBaseChange_overTensor_of_isBaseChange h
  have h₂ : IsBaseChange B₁ ((ofDual F₁).restrictScalars F.middle ∘ₗ δ) :=
    IsBaseChange.comp h₁ (isBaseChange_ofDual F₁)
  exact IsBaseChange.of_comp (isBaseChange_ofDual F) h₂

end OfDual

end dualizingModule

end DCAG.Discriminant
