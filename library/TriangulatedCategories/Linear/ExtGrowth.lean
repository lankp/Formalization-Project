/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Basic
public import TriangulatedCategories.Linear.ExtGrowth.Defs

/-!
# Polynomial growth of the groups $\operatorname{Hom}(E, F[n])$

In a `k`-linear category with a shift, the pair `(E, F)` has polynomial growth of extensions if the
dimensions of the `k`-modules $\operatorname{Hom}(E, F[n])$, $n \geq 0$, are bounded by $c (n+1)^d$
for some constants $c$ and $d$: `CategoryTheory.HasPolynomialExtGrowth`.  The condition is intrinsic
to the linear category with its shift: it is preserved and reflected by fully faithful linear
functors commuting with the shifts.

## Main definitions

* `CategoryTheory.Functor.mapShiftedHomLinearMap`,
  `CategoryTheory.Functor.mapShiftedHomLinearEquiv`: the linear map, and for a fully faithful
  functor the linear equivalence, from $\operatorname{Hom}(E, F[n])$ to
  $\operatorname{Hom}(G E, (G F)[n])$, of a linear functor commuting with the shifts.

## Main results

* `CategoryTheory.hasPolynomialExtGrowth_iff`: the bound in the definition.
* `CategoryTheory.hasPolynomialExtGrowth_iff_hasPolynomialGrowth_finrank`: over a division
  ring, the groups are finite-dimensional and their dimensions form a sequence of polynomial growth.
* `CategoryTheory.hasPolynomialExtGrowth_map_iff`: invariance under a fully faithful linear
  functor commuting with the shifts.
* `CategoryTheory.HasPolynomialExtGrowth.of_isZero`: a zero object satisfies it.
* `CategoryTheory.HasPolynomialExtGrowth.of_biprod`: the growth of $\operatorname{Hom}(E, F[n])$
  is bounded by that of the self-extensions of $E \oplus F$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §1.3 and §6.

## Tags

polynomial growth, Ext, linear category, shift
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory.Limits

namespace CategoryTheory

variable (k : Type w) {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

section Semiring

variable [Semiring k] [Linear k C]

variable {k}

/-- `HasPolynomialExtGrowth` in terms of its bound. -/
theorem hasPolynomialExtGrowth_iff {E F : C} : HasPolynomialExtGrowth k E F ↔
    ∃ c d : ℕ, ∀ n : ℕ, Module.rank k (E ⟶ F⟦(n : ℤ)⟧) ≤ ((c * (n + 1) ^ d : ℕ) : Cardinal.{v}) :=
  .rfl

/-- Polynomial growth of extensions passes along `k`-linear injections
$\operatorname{Hom}(E, F[n]) \to \operatorname{Hom}(E', F'[n])$. -/
theorem HasPolynomialExtGrowth.of_injective {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasShift D ℤ] [Linear k D] {E F : C} {E' F' : D} (h : HasPolynomialExtGrowth k E' F')
    (φ : ∀ n : ℕ, (E ⟶ F⟦(n : ℤ)⟧) →ₗ[k] (E' ⟶ F'⟦(n : ℤ)⟧))
    (hφ : ∀ n, Function.Injective (φ n)) : HasPolynomialExtGrowth k E F := by
  obtain ⟨c, d, hcd⟩ := hasPolynomialExtGrowth_iff.1 h
  refine hasPolynomialExtGrowth_iff.2 ⟨c, d, fun n ↦ ?_⟩
  have h := (LinearMap.lift_rank_le_of_injective (φ n) (hφ n)).trans
    (Cardinal.lift_le.{v}.2 (hcd n))
  rwa [Cardinal.lift_natCast, ← Cardinal.lift_natCast.{v', v}, Cardinal.lift_le] at h

/-- Polynomial growth of extensions is invariant under `k`-linear isomorphisms
$\operatorname{Hom}(E, F[n]) \cong \operatorname{Hom}(E', F'[n])$. -/
theorem hasPolynomialExtGrowth_congr {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasShift D ℤ] [Linear k D] {E F : C} {E' F' : D}
    (e : ∀ n : ℕ, (E ⟶ F⟦(n : ℤ)⟧) ≃ₗ[k] (E' ⟶ F'⟦(n : ℤ)⟧)) :
    HasPolynomialExtGrowth k E F ↔ HasPolynomialExtGrowth k E' F' :=
  ⟨fun h ↦ h.of_injective (fun n ↦ (e n).symm.toLinearMap) fun n ↦ (e n).symm.injective,
    fun h ↦ h.of_injective (fun n ↦ (e n).toLinearMap) fun n ↦ (e n).injective⟩

/-- A zero object has polynomial growth of extensions into every object; in particular the
notion is not vacuous. -/
theorem HasPolynomialExtGrowth.of_isZero {E : C} (hE : IsZero E) (F : C) :
    HasPolynomialExtGrowth k E F := by
  refine hasPolynomialExtGrowth_iff.2 ⟨1, 0, fun n ↦ ?_⟩
  have : Subsingleton (E ⟶ F⟦(n : ℤ)⟧) := ⟨fun f g ↦ hE.eq_of_src f g⟩
  rcases subsingleton_or_nontrivial k with hk | hk <;> simp

/-- The growth of $\operatorname{Hom}(E, F[n])$ is bounded by that of the self-extensions of
$E \oplus F$: "$\operatorname{Hom}(E,F[n])$ is a direct summand of
$\operatorname{Hom}(E\oplus F,(E\oplus F)[n])$" ([Lan26l, §1.3]). -/
theorem HasPolynomialExtGrowth.of_biprod [HasBinaryBiproducts C] {E F : C}
    (h : HasPolynomialExtGrowth k (E ⊞ F) (E ⊞ F)) : HasPolynomialExtGrowth k E F :=
  h.of_injective
    (fun n ↦ (Linear.leftComp k _ (biprod.fst : E ⊞ F ⟶ E)).comp
      (Linear.rightComp k E ((biprod.inr : F ⟶ E ⊞ F)⟦(n : ℤ)⟧'))) fun n ↦
    Function.LeftInverse.injective
      (g := fun x ↦ biprod.inl ≫ x ≫ (biprod.snd : E ⊞ F ⟶ F)⟦(n : ℤ)⟧') fun x ↦ by
        simp [← Functor.map_comp]

end Semiring

section DivisionRing

variable [DivisionRing k] [Linear k C]

/-- Over a division ring, polynomial growth of extensions means that the `k`-vector spaces
$\operatorname{Hom}(E, F[n])$, $n \geq 0$, are finite-dimensional and that their dimensions form a
sequence of polynomial growth: "$\{\dim_k\operatorname{Hom}(E,F[n])\}_{n\geq 0}$ has polynomial
growth" ([Lan26l, Theorem 5.5] (`thm:global_growth`)). -/
theorem hasPolynomialExtGrowth_iff_hasPolynomialGrowth_finrank (E F : C) :
    HasPolynomialExtGrowth k E F ↔ (∀ n : ℕ, Module.Finite k (E ⟶ F⟦(n : ℤ)⟧)) ∧
      HasPolynomialGrowth fun n : ℕ ↦ Module.finrank k (E ⟶ F⟦(n : ℤ)⟧) := by
  rw [hasPolynomialExtGrowth_iff, hasPolynomialGrowth_iff]
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨fun n ↦ Module.rank_lt_aleph0_iff.1 ((h n).trans_lt Cardinal.natCast_lt_aleph0),
      c, d, fun n ↦ Module.finrank_le_of_rank_le (h n)⟩
  · rintro ⟨hfin, c, d, h⟩
    refine ⟨c, d, fun n ↦ ?_⟩
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h n

end DivisionRing

section LinearFunctor

variable [Semiring k] [CategoryTheory.Linear k C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [HasShift D ℤ] [CategoryTheory.Linear k D] (G : C ⥤ D) [G.Additive] [G.Linear k] [G.CommShift ℤ]

/-- The `k`-linear map $\operatorname{Hom}(E, F[n]) \to \operatorname{Hom}(G E, (G F)[n])$ of a
linear functor `G` commuting with the shifts: Mathlib's `ShiftedHom.map`, as a linear map. -/
@[simps!]
def Functor.mapShiftedHomLinearMap (E F : C) (n : ℤ) :
    (E ⟶ F⟦n⟧) →ₗ[k] (G.obj E ⟶ (G.obj F)⟦n⟧) :=
  (Linear.rightComp k (G.obj E) ((G.commShiftIso n).hom.app F)).comp (G.mapLinearMap k)

/-- For a faithful linear functor `G` commuting with the shifts, the map $\operatorname{Hom}(E,
F[n]) \to \operatorname{Hom}(G E, (G F)[n])$ is injective. -/
theorem Functor.mapShiftedHomLinearMap_injective [G.Faithful] (E F : C) (n : ℤ) :
    Function.Injective (G.mapShiftedHomLinearMap k E F n) := fun _ _ huv ↦
  G.map_injective ((cancel_mono ((G.commShiftIso n).hom.app F)).1 huv)

variable {k} in
/-- A faithful linear functor commuting with the shifts reflects polynomial growth of
extensions. -/
theorem HasPolynomialExtGrowth.of_map [G.Faithful] {E F : C}
    (h : HasPolynomialExtGrowth k (G.obj E) (G.obj F)) : HasPolynomialExtGrowth k E F :=
  h.of_injective (fun n ↦ G.mapShiftedHomLinearMap k E F n) fun n ↦
    G.mapShiftedHomLinearMap_injective k E F n

/-- For a fully faithful linear functor `G` commuting with the shifts,
$\operatorname{Hom}(E, F[n]) \cong \operatorname{Hom}(G E, (G F)[n])$ as `k`-modules. -/
noncomputable def Functor.mapShiftedHomLinearEquiv [G.Full] [G.Faithful] (E F : C) (n : ℤ) :
    (E ⟶ F⟦n⟧) ≃ₗ[k] (G.obj E ⟶ (G.obj F)⟦n⟧) :=
  LinearEquiv.ofBijective (G.mapShiftedHomLinearMap k E F n)
    ⟨G.mapShiftedHomLinearMap_injective k E F n,
      fun v ↦ ⟨G.preimage (v ≫ (G.commShiftIso n).inv.app F), by simp⟩⟩

/-- For a fully faithful linear functor `G` commuting with the shifts, the isomorphism
$\operatorname{Hom}(E, F[n]) \cong \operatorname{Hom}(G E, (G F)[n])$ sends `u` to $G(u)$ followed
by the isomorphism $G(F[n]) \cong (G F)[n]$. -/
@[simp]
theorem Functor.mapShiftedHomLinearEquiv_apply [G.Full] [G.Faithful] (E F : C) (n : ℤ)
    (u : E ⟶ F⟦n⟧) :
    G.mapShiftedHomLinearEquiv k E F n u = G.map u ≫ (G.commShiftIso n).hom.app F :=
  rfl

/-- A fully faithful linear functor commuting with the shifts preserves and reflects polynomial
growth of extensions: the condition is intrinsic to the linear category with its shift. -/
theorem hasPolynomialExtGrowth_map_iff [G.Full] [G.Faithful] (E F : C) :
    HasPolynomialExtGrowth k (G.obj E) (G.obj F) ↔ HasPolynomialExtGrowth k E F :=
  (hasPolynomialExtGrowth_congr fun n ↦ G.mapShiftedHomLinearEquiv k E F n).symm

end LinearFunctor

end CategoryTheory
