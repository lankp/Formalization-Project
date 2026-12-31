/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/RegularSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.Criterion
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase

/-!
# Flatness over a regular local ring from a regular sequence

## Main results

* `Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map`: let `R → S` be a local
  homomorphism from a regular local ring to a Noetherian local ring and let `M` be a finite
  `S`-module. If the image of a regular system of parameters of `R` is weakly `M`-regular, then `M`
  is flat over `R`.

## References

* [Stacks, Tag 07DY](https://stacks.math.columbia.edu/tag/07DY)
* [Stacks, Tag 00ML](https://stacks.math.columbia.edu/tag/00ML)

## Tags

flat module, regular local ring, regular system of parameters, regular sequence,
local criterion of flatness
-/

@[expose] public section

universe u v w

open IsLocalRing Pointwise RingTheory.Sequence TensorProduct

namespace DCAG.Flatness.RegularParameters

/-- Every module over a field is flat. -/
private theorem flat_of_isField {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (h : IsField R) : Module.Flat R M :=
  let := h.toField
  Module.Flat.of_free

/-- If `x` is a nonzerodivisor on `M`, then the map `xR ⊗_R M → R ⊗_R M` induced by the
inclusion `xR ⊆ R` is injective. -/
theorem rTensor_subtype_span_singleton_injective_of_isSMulRegular {R : Type*}
    [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) :
    Function.Injective ((Ideal.span {x} : Ideal R).subtype.rTensor M) := by
  set J : Ideal R := Ideal.span {x}
  set φ : R →ₗ[R] J := LinearMap.toSpanSingleton R J ⟨x, Ideal.mem_span_singleton_self x⟩ with hφ
  have hsurj : Function.Surjective (φ.rTensor M) := by
    refine LinearMap.rTensor_surjective M fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, by ext; simp [hφ, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  have key : (J.subtype ∘ₗ φ).rTensor M = x • LinearMap.id := by
    ext m
    simp [hφ, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', smul_eq_mul]
  have hreg : IsSMulRegular (R ⊗[R] M) x :=
    (LinearEquiv.isSMulRegular_congr' (TensorProduct.lid R M) x).mpr hx
  refine Function.Injective.of_comp_right ?_ hsurj
  rw [← LinearMap.coe_comp, ← LinearMap.rTensor_comp, key]
  exact fun a b h ↦ hreg (by simpa using h)

/-- Let `x ∈ 𝔪_R` be a nonzerodivisor on `M`. If `M ⧸ xM` is flat over `R ⧸ xR`, then `M` is flat
over `R`. -/
private theorem flat_of_isSMulRegular_of_flat_quotSMulTop {R : Type u} (S : Type v) (M : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M] {x : R}
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x)
    [Module (R ⧸ Ideal.span {x}) (QuotSMulTop (algebraMap R S x) M)]
    [IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop (algebraMap R S x) M)]
    (hflat : Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop (algebraMap R S x) M)) :
    Module.Flat R M :=
  have hxM : Submodule.restrictScalars R (algebraMap R S x • (⊤ : Submodule S M))
      = Ideal.span {x} • (⊤ : Submodule R M) := by
    rw [element_smul_restrictScalars, Submodule.restrictScalars_top,
      Submodule.ideal_span_singleton_smul]
  Module.Flat.of_rTensor_subtype_injective_of_flat_quotient S M (Ideal.span {x})
    (Ideal.span_singleton_ne_top ((mem_maximalIdeal x).mp hx))
    (rTensor_subtype_span_singleton_injective_of_isSMulRegular M hreg)
    (Module.Flat.of_linearEquiv
      (((Submodule.quotEquivOfEq _ _ hxM.symm).trans
        (Submodule.Quotient.restrictScalarsEquiv R _)).extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective))

/-- If `f₁` is surjective and `g ∘ f₁ = f₂` is a local homomorphism, then `g` is a local
homomorphism. -/
private theorem isLocalHom_of_comp_surjective {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] {f₁ : R →+* S} {g : S →+* T} (f₂ : R →+* T) (hf₂ : IsLocalHom f₂)
    (hf₁ : Function.Surjective f₁) (h : ∀ a, g (f₁ a) = f₂ a) : IsLocalHom g := by
  have := hf₂
  refine ⟨fun {a} ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hf₁ a
  rw [h] at ha
  exact (isUnit_of_map_unit f₂ b ha).map f₁

/-- If a list `x :: rest` generates the maximal ideal of a local ring `R`, then the images of
`rest` generate the maximal ideal of `R ⧸ xR`. -/
theorem ofList_map_mk_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (x : R)
    (rest : List R) [IsLocalRing (R ⧸ Ideal.span {x})]
    (hxs : Ideal.ofList (x :: rest) = maximalIdeal R) :
    Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x})))
      = maximalIdeal (R ⧸ Ideal.span {x}) := by
  rw [← Ideal.map_ofList, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← hxs,
    Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]

/-- The quotient of a local ring by an element of the maximal ideal is local. -/
private theorem isLocalRing_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) :=
  isLocalRing_quotient (Ideal.span_singleton_ne_top ((mem_maximalIdeal x).mp hx))

/-- If `R → S` is a local homomorphism, then so is `R ⧸ xR → S ⧸ xS`. -/
private theorem isLocalHom_quotient_span_singleton {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] (x : R)
    [Algebra (R ⧸ Ideal.span {x}) (S ⧸ Ideal.span {algebraMap R S x})]
    [IsScalarTower R (R ⧸ Ideal.span {x}) (S ⧸ Ideal.span {algebraMap R S x})]
    [Nontrivial (S ⧸ Ideal.span {algebraMap R S x})] :
    IsLocalHom (algebraMap (R ⧸ Ideal.span {x}) (S ⧸ Ideal.span {algebraMap R S x})) := by
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {algebraMap R S x})) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  exact isLocalHom_of_comp_surjective ((Ideal.Quotient.mk _).comp (algebraMap R S))
    (RingHom.isLocalHom_comp _ _) Ideal.Quotient.mk_surjective fun a ↦
      (IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {x}) _ a).symm

/-- Let `R` be a Noetherian local ring whose maximal ideal is generated by a list `xs` of length
`n`. If the image of `xs` in `S` is weakly `M`-regular, then `M` is flat over `R`. -/
private theorem flat_of_ofList_eq_maximalIdeal_of_isWeaklyRegular {R : Type u} (S : Type v)
    (M : Type w) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M] (n : ℕ) (xs : List R)
    (hlen : xs.length = n) (hxs : Ideal.ofList xs = maximalIdeal R)
    (hreg : IsWeaklyRegular M (xs.map (algebraMap R S))) : Module.Flat R M := by
  induction n generalizing R S M with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hlen
    exact flat_of_isField M (isField_iff_maximalIdeal_eq.mpr (hxs ▸ Ideal.ofList_nil))
  | succ n ih =>
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    have hx : x ∈ maximalIdeal R :=
      hxs ▸ Ideal.ofList_cons x rest ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self x)
    let R' := R ⧸ Ideal.span {x}
    let S' := S ⧸ Ideal.span {algebraMap R S x}
    have : IsLocalRing R' := isLocalRing_quotient_span_singleton hx
    have : IsLocalRing S' := isLocalRing_quotient_span_singleton
      (map_maximalIdeal_le (algebraMap R S) (Ideal.mem_map_of_mem _ hx))
    let : Algebra R' S' := Ideal.Quotient.algebraQuotientOfLEComap
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_self _))
    have : IsScalarTower R R' S' := .of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalHom (algebraMap R' S') := isLocalHom_quotient_span_singleton x
    let N := QuotSMulTop (algebraMap R S x) M
    let : Module R' N := Module.compHom N (algebraMap R' S')
    have : IsScalarTower R' S' N := .of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower R S' N := .to₁₃₄ R S S' N
    have : IsScalarTower R R' N := .to₁₂₄ R R' S' N
    have : Module.Finite S' N := .of_restrictScalars_finite S _ _
    rw [List.map_cons, isWeaklyRegular_cons_iff', List.map_map] at hreg
    exact flat_of_isSMulRegular_of_flat_quotSMulTop S M hx
      ((isSMulRegular_algebraMap_iff S).mp hreg.1)
      (ih S' N (rest.map (Ideal.Quotient.mk _)) (by simpa using hlen)
        (ofList_map_mk_eq_maximalIdeal x rest hxs) (by rw [List.map_map]; exact hreg.2))

open IsLocalRing RingTheory.Sequence in
/-- Let `R → S` be a local homomorphism from a regular local ring to a Noetherian local ring and let
`M` be a finite `S`-module. If the image in `S` of a regular system of parameters of `R` is weakly
`M`-regular, then `M` is flat over `R`. -/
@[stacks 07DY]
theorem _root_.Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map
    {R : Type*} (S : Type*) (M : Type*) [CommRing R] [IsRegularLocalRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (xs : List R) (hxs : Ideal.ofList xs = maximalIdeal R)
    (hmin : xs.length = (maximalIdeal R).spanFinrank)
    (hreg : IsWeaklyRegular M (xs.map (algebraMap R S))) :
    Module.Flat R M := by
  let _ := hmin
  exact flat_of_ofList_eq_maximalIdeal_of_isWeaklyRegular S M xs.length xs rfl hxs hreg

end DCAG.Flatness.RegularParameters
