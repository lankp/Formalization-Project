/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.OrderOfVanishing.Basic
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
public import Preliminaries.CommutativeAlgebra.Length.FiniteLengthSerre
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
import Preliminaries.DerivedCategories.DerivedCategory.KGroup
import Preliminaries.DerivedCategories.KGroup.Basic

/-!
# The alternating sum of the lengths of the cohomology of a complex

Let `R` be a ring.  For a bounded object `M` of `D(R)` whose cohomology modules have finite length,
the alternating sum `∑ (-1)ⁱ length Hⁱ(M)` is additive on distinguished triangles.  Hence the
objects for which it is divisible by a given integer form a triangulated subcategory.

## Main definitions

* `DerivedCategory.homologyLength`: the alternating sum.
* `DerivedCategory.homologyLengthDvd`: the objects for which it is divisible by `d`.

## Main results

* `DerivedCategory.homologyLength_eq_add_of_distTriang`: the additivity.
* `DerivedCategory.homologyLength_singleFunctor`: the value at a module.
* `DerivedCategory.isTriangulated_homologyLengthDvd`: the triangulated subcategory.

## Implementation notes

The additivity is AxiomMath's theorem that the Euler characteristic is a homomorphism on the zeroth
`K`-group, `DerivedCategory.exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass` (Stacks, Tag
0FCS), composed with the length homomorphism `ModuleCat.finiteLengthHom`.

## Tags

length, Euler characteristic, derived category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategoryB

universe w u

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The alternating sum `∑ (-1)ⁱ length Hⁱ(M)` for an object `M` of the derived category of
`R`-modules.  It is meaningful for bounded objects whose cohomology modules have finite length. -/
def homologyLength (M : DerivedCategory (ModuleCat.{u} R)) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
    (Module.length R ((homologyFunctor (ModuleCat.{u} R) i).obj M)).toNat

/-- The bounded objects of `D(R)` whose cohomology modules have finite length and for which the
alternating sum of these lengths is divisible by `d`. -/
def homologyLengthDvd (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] (d : ℤ) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  fun M ↦ derivedCategoryBBounded (ModuleCat.isFiniteLength R) M ∧ d ∣ homologyLength M

/-- Isomorphic objects have the same alternating sum of lengths. -/
theorem homologyLength_congr {M N : DerivedCategory (ModuleCat.{u} R)} (e : M ≅ N) :
    homologyLength M = homologyLength N :=
  finsum_congr fun i ↦ by
    rw [((homologyFunctor (ModuleCat.{u} R) i).mapIso e).toLinearEquiv.length_eq]

private instance isClosedUnderIsomorphisms_bounded_isFiniteLength :
    (derivedCategoryBBounded (ModuleCat.isFiniteLength R)).IsClosedUnderIsomorphisms :=
  derivedCategoryBBounded_isClosedUnderIsomorphisms _ (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

/-- The alternating sum of lengths is the value of a homomorphism on the zeroth `K`-group of the
bounded objects whose cohomology modules have finite length. -/
private theorem exists_addMonoidHom_eq_homologyLength :
    ∃ φ : K0 (derivedCategoryBBounded (ModuleCat.isFiniteLength R)).FullSubcategory →+ ℤ,
      ∀ M, φ (K0.cls M) = homologyLength M.obj := by
  have hP : derivedCategoryBBounded (ModuleCat.isFiniteLength R) =
      (TStructure.t (C := ModuleCat.{u} R)).bounded ⊓
        fun X ↦ ∀ n : ℤ, ModuleCat.isFiniteLength R ((homologyFunctor _ n).obj X) := by
    ext X
    exact and_congr (and_congr (exists_congr fun a ↦ (isGE_iff X a).symm)
      (exists_congr fun b ↦ (isLE_iff X b).symm)) Iff.rfl
  obtain ⟨e, -, -, he⟩ := exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass _ hP
  refine ⟨(ModuleCat.finiteLengthHom R).comp e.symm.toAddMonoidHom, fun M ↦ ?_⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := M.property.1
  refine (congrArg (ModuleCat.finiteLengthHom R) (he M)).trans
    ((AddMonoidHom.map_finsum _ ?_).trans (finsum_congr fun i ↦ ?_))
  · refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
    by_contra h
    refine hi ?_
    have h0 : IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj M.obj) := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact h.elim (ha i) (hb i)
    exact (congrArg _ (KZero.mk_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ (h0.eq_of_src _ _))))).trans (smul_zero _)
  · rw [map_zsmul, ModuleCat.finiteLengthHom_mk, smul_eq_mul]

/-- The alternating sum of the lengths of the cohomology modules is additive on distinguished
triangles of bounded objects whose cohomology modules have finite length. -/
theorem homologyLength_eq_add_of_distTriang {T : Triangle (DerivedCategory (ModuleCat.{u} R))}
    (hT : T ∈ distTriang _)
    (h₁ : derivedCategoryBBounded (ModuleCat.isFiniteLength R) T.obj₁)
    (h₃ : derivedCategoryBBounded (ModuleCat.isFiniteLength R) T.obj₃) :
    homologyLength T.obj₂ = homologyLength T.obj₁ + homologyLength T.obj₃ := by
  let P := derivedCategoryBBounded (ModuleCat.isFiniteLength R)
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_eq_homologyLength (R := R)
  have h₂ : P T.obj₂ := P.ext_of_isTriangulatedClosed₂ T hT h₁ h₃
  let T' : Triangle P.FullSubcategory := .mk (X := ⟨_, h₁⟩) (Y := ⟨_, h₂⟩) (Z := ⟨_, h₃⟩)
    (P.homMk T.mor₁) (P.homMk T.mor₂)
    (P.homMk (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app ⟨_, h₁⟩))
  have hT' : T' ∈ distTriang _ := isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [T']) (by simp [T'])
      (by simp [T']))
  have h := congrArg φ (K0.cls_rel T' hT')
  rw [map_sub, map_sub, hφ, hφ, hφ, map_zero, sub_sub, sub_eq_zero] at h
  exact h

/-- The shift by `n` multiplies the alternating sum of lengths by `(-1)ⁿ`. -/
theorem homologyLength_shift (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    homologyLength (M⟦n⟧) = n.negOnePow * homologyLength M := by
  refine Eq.trans (finsum_congr fun i ↦ ?_) ((finsum_comp_equiv (Equiv.addLeft n)).trans
    (smul_finsum (n.negOnePow : ℤ) _).symm)
  have h := (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app
    M).toLinearEquiv.length_eq
  refine (congrArg (fun l ↦ (i.negOnePow : ℤ) * (ENat.toNat l : ℤ)) h).trans ?_
  rw [Equiv.coe_addLeft, Int.negOnePow_add, smul_eq_mul, ← mul_assoc, Units.val_mul, ← mul_assoc,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rfl

/-- The alternating sum of lengths of a module of finite length, as a complex in degree `0`, is its
length. -/
theorem homologyLength_singleFunctor (N : ModuleCat.{u} R) :
    homologyLength ((singleFunctor _ 0).obj N) = (Module.length R N).toNat := by
  rw [homologyLength, finsum_eq_single _ 0 fun i hi ↦ ?_, Int.negOnePow_zero, Units.val_one,
    one_mul]
  · exact congrArg (fun l ↦ (ENat.toNat l : ℤ))
      ((singleFunctorCompHomologyFunctorIso _ 0).app N).toLinearEquiv.length_eq
  · have h : IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj ((singleFunctor _ 0).obj N)) :=
      hi.lt_or_gt.elim (fun h ↦ isZero_of_isGE _ 0 i h) fun h ↦ isZero_of_isLE _ 0 i h
    have := ModuleCat.subsingleton_of_isZero h
    simp

/-- The property defining `DerivedCategory.homologyLengthDvd` is invariant under isomorphisms. -/
instance isClosedUnderIsomorphisms_homologyLengthDvd (d : ℤ) :
    (homologyLengthDvd R d).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(derivedCategoryBBounded _).prop_of_iso e h.1, homologyLength_congr e ▸ h.2⟩

/-- The bounded objects whose cohomology modules have finite length and for which the alternating
sum of the lengths is divisible by `d` form a triangulated subcategory. -/
instance isTriangulated_homologyLengthDvd (d : ℤ) : (homologyLengthDvd R d).IsTriangulated where
  exists_zero := by
    obtain ⟨M, hM, h⟩ :=
      (derivedCategoryBBounded (ModuleCat.isFiniteLength R)).exists_prop_of_containsZero
    have h0 : homologyLength M = 0 := finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      have := ModuleCat.subsingleton_of_isZero
        ((homologyFunctor (ModuleCat.{u} R) i).map_isZero hM)
      simp
    exact ⟨M, hM, h, h0 ▸ dvd_zero d⟩
  isStableUnderShiftBy n := ⟨fun M h ↦ ⟨(derivedCategoryBBounded _).le_shift n _ h.1,
    homologyLength_shift M n ▸ h.2.mul_left _⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    ⟨(derivedCategoryBBounded _).ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1,
      homologyLength_eq_add_of_distTriang hT h₁.1 h₃.1 ▸ dvd_add h₁.2 h₃.2⟩

end DerivedCategory
