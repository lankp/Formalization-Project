/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Morphisms from a complex concentrated in one degree

A morphism of cochain complexes `M[-n] ⟶ K` is a cocycle `M ⟶ Kⁿ`, and a homotopy between two such
morphisms is a morphism `M ⟶ Kⁿ⁻¹` whose coboundary is the difference of the cocycles.

## Main definitions

* `CochainComplex.fromSingle`: the morphism given by a cocycle.
* `CochainComplex.homotopyFromSingle`: the homotopy given by a morphism `M ⟶ Kⁿ⁻¹`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] {M N : C}
  {K L : CochainComplex C ℤ} {m n p : ℤ}

/-- The cocycle `M ⟶ Kⁿ` of a morphism `M[-n] ⟶ K`. -/
noncomputable def toCocycle (f : (singleFunctor C n).obj M ⟶ K) : M ⟶ K.X n :=
  (singleObjXSelf (.up ℤ) n M).inv ≫ f.f n

/-- The morphism of complexes `M[-n] ⟶ K` given by a cocycle `M ⟶ Kⁿ`. -/
noncomputable def fromSingle (hp : n + 1 = p) (z : M ⟶ K.X n) (hz : z ≫ K.d n p = 0) :
    (singleFunctor C n).obj M ⟶ K :=
  mkHomFromSingle z fun k hk ↦ by
    obtain rfl : p = k := hp.symm.trans hk
    exact hz

/-- The cocycle of the morphism $M[-n]\to K$ given by a cocycle $z\colon M\to K^n$ is `z`. -/
@[simp]
theorem toCocycle_fromSingle (hp : n + 1 = p) (z : M ⟶ K.X n) (hz : z ≫ K.d n p = 0) :
    toCocycle (fromSingle hp z hz) = z := by
  simp [toCocycle, fromSingle]

/-- The cocycle of the zero morphism $M[-n]\to K$ is zero. -/
@[simp]
theorem toCocycle_zero : toCocycle (0 : (singleFunctor C n).obj M ⟶ K) = 0 := by
  simp [toCocycle]

/-- The morphism $M\to K^n$ given by a morphism of complexes $M[-n]\to K$ is a cocycle: its
composite with each differential $K^n\to K^p$ is zero. -/
theorem toCocycle_comp_d (f : (singleFunctor C n).obj M ⟶ K) (p : ℤ) :
    toCocycle f ≫ K.d n p = 0 := by
  rw [toCocycle, Category.assoc, f.comm]
  simp [singleFunctor]

/-- The cocycle of a composite $M[-n]\to K\to L$ is the composite of the cocycle $M\to K^n$ with
$K^n\to L^n$. -/
@[simp]
theorem toCocycle_comp (f : (singleFunctor C n).obj M ⟶ K) (g : K ⟶ L) :
    toCocycle (f ≫ g) = toCocycle f ≫ g.f n := by
  simp [toCocycle]

/-- For $g\colon N\to M$ and $f\colon M[-n]\to K$, the cocycle of the composite
$N[-n]\to M[-n]\to K$ is the composite of `g` with the cocycle of `f`. -/
theorem toCocycle_singleFunctor_map_comp (g : N ⟶ M) (f : (singleFunctor C n).obj M ⟶ K) :
    toCocycle ((singleFunctor C n).map g ≫ f) = g ≫ toCocycle f := by
  simp [toCocycle, singleFunctor, single_map_f_self]

/-- As a cochain of degree `0`, a morphism of complexes $f\colon M[-n]\to K$ is the cochain given by
its cocycle $M\to K^n$. -/
theorem ofHom_eq_fromSingleMk_toCocycle (f : (singleFunctor C n).obj M ⟶ K) :
    Cochain.ofHom f = Cochain.fromSingleMk (toCocycle f) (add_zero n) :=
  (Cochain.fromSingleEquiv (add_zero n)).injective (by simp [Cochain.fromSingleEquiv, toCocycle])

/-- A morphism `M[-n] ⟶ K` is determined by its cocycle. -/
theorem toCocycle_injective :
    Function.Injective (toCocycle : ((singleFunctor C n).obj M ⟶ K) → (M ⟶ K.X n)) :=
  fun f g h ↦ Cochain.ofHom_injective (by
    rw [ofHom_eq_fromSingleMk_toCocycle, ofHom_eq_fromSingleMk_toCocycle, h])

/-- Morphisms `M[-n] ⟶ K` whose cocycles differ by a coboundary are homotopic. -/
noncomputable def homotopyFromSingle (hm : m + 1 = n) (f g : (singleFunctor C n).obj M ⟶ K)
    (y : M ⟶ K.X m) (h : toCocycle f = toCocycle g + y ≫ K.d m n) : Homotopy f g :=
  (Cochain.equivHomotopy _ _).symm ⟨Cochain.fromSingleMk y (show n + (-1) = m by lia), by
    rw [Cochain.δ_fromSingleMk _ _ 0 n (add_zero n), ofHom_eq_fromSingleMk_toCocycle,
      ofHom_eq_fromSingleMk_toCocycle, h, Cochain.fromSingleMk_add, add_comm]⟩

/-- The homotopies `homotopyFromSingle` are natural in the object `M`. -/
theorem singleFunctor_map_f_comp_homotopyFromSingle_hom (hm : m + 1 = n)
    {f g : (singleFunctor C n).obj M ⟶ K} {y : M ⟶ K.X m}
    (h : toCocycle f = toCocycle g + y ≫ K.d m n) {f' g' : (singleFunctor C n).obj N ⟶ K}
    {y' : N ⟶ K.X m} (h' : toCocycle f' = toCocycle g' + y' ≫ K.d m n) (a : N ⟶ M)
    (ha : a ≫ y = y') (i j : ℤ) :
    ((singleFunctor C n).map a).f i ≫ (homotopyFromSingle hm f g y h).hom i j =
      (homotopyFromSingle hm f' g' y' h').hom i j := by
  subst ha
  by_cases hij : i + (-1) = j
  · have := Cochain.congr_v (Cochain.fromSingleMk_precomp a y (show n + (-1) = m by lia)) i j hij
    simpa [homotopyFromSingle, Cochain.equivHomotopy, hij] using this.symm
  · simp [homotopyFromSingle, Cochain.equivHomotopy, hij]

/-- The cocycles of homotopic morphisms `M[-n] ⟶ K` differ by a coboundary. -/
theorem exists_toCocycle_eq_add_of_homotopy {f g : (singleFunctor C n).obj M ⟶ K}
    (h : Homotopy f g) (hm : m + 1 = n) :
    ∃ y : M ⟶ K.X m, toCocycle f = toCocycle g + y ≫ K.d m n := by
  refine ⟨(singleObjXSelf (.up ℤ) n M).inv ≫ h.hom n m, ?_⟩
  rw [toCocycle, h.comm n, dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m n from hm)]
  simp [toCocycle, singleFunctor, add_comm]

end CochainComplex
