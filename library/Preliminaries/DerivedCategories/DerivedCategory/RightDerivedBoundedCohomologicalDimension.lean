/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedBoundedCohomologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Preliminaries.Categories.Localization.RightResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimension.Resolution
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
import Preliminaries.MoreOnAlgebra.CyclesShortComplex
import Preliminaries.Tags.StacksAttribute

/-!
# The right derived functor on the unbounded derived category, in bounded cohomological dimension

Let `F : 𝒜 ⥤ ℬ` be a left exact functor of abelian categories such that every object of `𝒜` embeds
into a right acyclic one and `Rⁿ F = 0` for some `n`.  Then `RF` exists on all of `D(𝒜)`, is
computed by the complexes with right acyclic terms, which are enough, and has amplitude in
`[0, n - 1]`.

## Main results

* `CategoryTheory.Functor.hasRightDerivedFunctor_of_isZero_rightDerived`: this statement.
* `DCAG.RightDerivedBoundedDimension.isTriangulated_of_acyclic_replacements`: a right derived
  functor on `D(𝒜)` is triangulated if enough complexes with terms in a class of objects compute it.

## Implementation notes

An object `X` is right acyclic if `X[0]` computes `RF` in the sense of [Stacks, Tag 05SX], that is
`CategoryTheory.Functor.ComputesRightDerived`.  Invertibility of the unit of `RF⁺` at `X[0]` is a
weaker condition for a right derived functor that is not pointwise.

## References

* [Stacks Project, Tag 07K7](https://stacks.math.columbia.edu/tag/07K7)
* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 05SX](https://stacks.math.columbia.edu/tag/05SX)
* [Stacks Project, Tag 05TA](https://stacks.math.columbia.edu/tag/05TA)
* [Stacks Project, Tag 07K6](https://stacks.math.columbia.edu/tag/07K6)
-/

@[expose] public section

open CategoryTheory Limits ZeroObject DerivedCategory Pretriangulated

namespace DCAG.RightDerivedBoundedDimension

universe v₁ v₂ u₁ u₂

section Plus

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive]
  (RF : Plus A ⥤ Plus B) (α : F.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶ Plus.Qh ⋙ RF)
  [RF.CommShift ℤ] [RF.IsTriangulated]
  (hGE : ∀ X : A, (RF.obj ((Plus.singleFunctor A 0).obj X)).IsGE 0)
  (hres : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y), Mono i ∧
    IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Y)))

/-! ### The functors `Rⁱ F` of a triangulated `RF` with enough objects computing it -/

/-- `RF` sends the triangle of a short exact sequence, seen through `X ↦ X[0]`, to a
distinguished triangle. -/
private lemma exists_distTriang_map_single (S : ShortComplex A) (hS : S.ShortExact) :
    ∃ δ, RF.mapTriangle.obj (Triangle.mk ((Plus.singleFunctor A 0).map S.f)
      ((Plus.singleFunctor A 0).map S.g) δ) ∈ distTriang (Plus B) := by
  obtain ⟨δ, hT⟩ := Functor.exists_distTriang_singleFunctor (A := A) hS
  exact ⟨δ, RF.map_distinguished _ hT⟩

include hGE in
/-- If `RF(X[0])` lives in degrees `≥ 0` for every `X`, then `R⁰ F` is left exact: the long exact
homology sequence of the image of the triangle of a short exact sequence starts in degree `0`. -/
private lemma preservesFiniteLimits_singleFunctor_comp_homologyFunctor :
    PreservesFiniteLimits (Plus.singleFunctor A 0 ⋙ RF ⋙ Plus.homologyFunctor B 0) := by
  have : (Plus.singleFunctor A 0 ⋙ RF ⋙ Plus.homologyFunctor B 0).Additive := inferInstance
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  obtain ⟨δ, hT'⟩ := exists_distTriang_map_single RF S hS
  have hz : IsZero (((Plus.homologyFunctor B 0).shift (-1 : ℤ)).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₃))) := by
    have := hGE S.X₃
    exact Plus.isZero_homology_of_isGE _ 0 (-1) (by norm_num)
  refine ⟨(Plus.homologyFunctor B 0).homologySequence_exact₂ _ hT' 0, ?_⟩
  exact ((Plus.homologyFunctor B 0).homologySequence_mono_shift_map_mor₁_iff
    _ hT' (-1) 0 (by ring)).2 (hz.eq_of_src _ _)

include hGE hres in
/-- For left exact `F`, the map `F(X) ⟶ R⁰ F(X)` is invertible. -/
private lemma isIso_homology_zero_unit [PreservesFiniteLimits F] (X : A) :
    IsIso ((Plus.homologyFunctor B 0).map
      (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X))) := by
  have h₂ := preservesFiniteLimits_singleFunctor_comp_homologyFunctor RF hGE
  let β := Functor.whiskerRight (Functor.whiskerLeft
    (HomotopyCategory.Plus.singleFunctor A 0) α) (Plus.homologyFunctor B 0)
  have i₁ : PreservesFiniteLimits ((HomotopyCategory.Plus.singleFunctor A 0 ⋙
      F.mapHomotopyCategoryPlus ⋙ Plus.Qh) ⋙ Plus.homologyFunctor B 0) :=
    preservesFiniteLimits_of_natIso (Functor.rightDerivedZeroSourceIso F).symm
  have i₂ : PreservesFiniteLimits ((HomotopyCategory.Plus.singleFunctor A 0 ⋙
      Plus.Qh ⋙ RF) ⋙ Plus.homologyFunctor B 0) :=
    preservesFiniteLimits_of_natIso (Functor.rightDerivedZeroTargetIso RF).symm
  obtain ⟨Y, i, hi, hY⟩ := hres X
  obtain ⟨Z, j, hj, hZ⟩ := hres (cokernel i)
  let g := cokernel.π i ≫ j
  have w : i ≫ g = 0 := by simp [g]
  have hlim : IsLimit (KernelFork.ofι i w) := by
    let k := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)
    exact isKernelCompMono k j rfl
  have : IsIso (β.app Y) := inferInstanceAs (IsIso ((Plus.homologyFunctor B 0).map
    (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Y))))
  have : IsIso (β.app Z) := inferInstanceAs (IsIso ((Plus.homologyFunctor B 0).map
    (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Z))))
  exact Functor.isIso_app_of_isLimit_kernelFork w β hlim

/-- `Hⁱ(RF(X[0]))`, read through the two presentations of the complex `X[0]`. -/
private noncomputable def homologyTargetIso (X : A) (i : ℤ) :
    (Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X)) ≅
      (Plus.homologyFunctor B i).obj ((Plus.Qh ⋙ RF).obj
        ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) :=
  (Plus.homologyFunctor B i).mapIso (RF.mapIso ((Functor.singleFunctorPlusIsoCompQh 0).app X))

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- If `X[0]` computes `RF`, then `Rⁱ F(X) = 0` for `i ≠ 0`. -/
private lemma isZero_homology_of_isIso_unit (X : A)
    (hX : IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)))
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X))) :=
  (F.isZero_homologyFunctor_obj_map_singleFunctor_obj X i hi).of_iso
    (homologyTargetIso RF X i ≪≫
      ((Plus.homologyFunctor B i).mapIso (asIso (α.app _))).symm)

include hGE hres in
/-- For left exact `F`, if `Rⁱ F(X) = 0` for all `i > 0` then `X[0]` computes `RF`. -/
private lemma isIso_unit_of_isZero_homology_pos [PreservesFiniteLimits F] (X : A)
    (hX : ∀ i : ℤ, 0 < i →
      IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X)))) :
    IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := by
  apply (Plus.isIso_iff _).2
  intro i
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := hGE X
    exact (F.isZero_homologyFunctor_obj_map_singleFunctor_obj X i hi.ne).isIso
      ((Plus.isZero_homology_of_isGE _ 0 i hi).of_iso (homologyTargetIso RF X i).symm) _
  · exact isIso_homology_zero_unit F RF α hGE hres X
  · exact (F.isZero_homologyFunctor_obj_map_singleFunctor_obj X i hi.ne').isIso
      ((hX i hi).of_iso (homologyTargetIso RF X i).symm) _

/-- The long exact sequence of `Rⁱ F` attached to a short exact sequence `0 → X₁ → X₂ → X₃ → 0`:
`Rⁱ⁺¹ F(X₁) = 0` and `Rⁱ F(X₂) = 0` give `Rⁱ F(X₃) = 0`. -/
private lemma isZero_homology_right_of_shortExact (S : ShortComplex A) (hS : S.ShortExact)
    (i : ℤ)
    (h₁ : IsZero ((Plus.homologyFunctor B (i + 1)).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₁))))
    (h₂ : IsZero ((Plus.homologyFunctor B i).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₂)))) :
    IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj S.X₃))) := by
  obtain ⟨δ, hT'⟩ := exists_distTriang_map_single RF S hS
  exact ((Plus.homologyFunctor B 0).homologySequence_exact₃ _ hT' i (i + 1) rfl).isZero_X₂
    (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- The long exact sequence of `Rⁱ F` attached to a short exact sequence `0 → X₁ → X₂ → X₃ → 0`:
`Rⁱ⁺¹ F(X₂) = 0` and `Rⁱ F(X₃) = 0` give `Rⁱ⁺¹ F(X₁) = 0`. -/
private lemma isZero_homology_left_of_shortExact (S : ShortComplex A) (hS : S.ShortExact)
    (i : ℤ)
    (h₂ : IsZero ((Plus.homologyFunctor B (i + 1)).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₂))))
    (h₃ : IsZero ((Plus.homologyFunctor B i).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₃)))) :
    IsZero ((Plus.homologyFunctor B (i + 1)).obj
      (RF.obj ((Plus.singleFunctor A 0).obj S.X₁))) := by
  obtain ⟨δ, hT'⟩ := exists_distTriang_map_single RF S hS
  exact ((Plus.homologyFunctor B 0).homologySequence_exact₁ _ hT' i (i + 1) rfl).isZero_X₂
    (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

include hres in
/-- If every object embeds into one computing `RF` and `Rⁿ F = 0` with `n > 0`, then
`Rᵐ F = 0` for all `m ≥ n`. -/
private lemma isZero_homology_ge (n : ℕ)
    (hzero : ∀ X : A, IsZero ((Plus.homologyFunctor B n).obj
      (RF.obj ((Plus.singleFunctor A 0).obj X)))) :
    ∀ (m : ℕ), n ≤ m → ∀ X : A, IsZero ((Plus.homologyFunctor B m).obj
      (RF.obj ((Plus.singleFunctor A 0).obj X))) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hzero
  | succ m hm ih =>
    intro X
    obtain ⟨Y, f, hf, hY⟩ := hres X
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_cokernel f }
    simpa only [Nat.cast_add, Nat.cast_one] using isZero_homology_left_of_shortExact RF
      (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)) hS m
      (isZero_homology_of_isIso_unit F RF α Y hY (m + 1) (by lia)) (ih (cokernel f))

section Dimension

variable (N : ℕ)
  (hv : ∀ (m : ℕ), N ≤ m → ∀ X : A, IsZero ((Plus.homologyFunctor B m).obj
    (RF.obj ((Plus.singleFunctor A 0).obj X))))

/-- The function `d(X) = max ({0} ∪ {i | Rⁱ F(X) ≠ 0})`, defined using the bound `N` beyond which
all `Rⁱ F` vanish. -/
private noncomputable def dimension (X : A) : ℕ := by
  classical
  exact Nat.find (show ∃ d : ℕ, ∀ i : ℕ, d < i →
    IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X))) from
    ⟨N, fun i hi ↦ hv i hi.le X⟩)

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- `d(X) ≤ r` if and only if `Rⁱ F(X) = 0` for all `i > r`. -/
private lemma dimension_le_iff (X : A) (r : ℕ) :
    dimension RF N hv X ≤ r ↔ ∀ i : ℕ, r < i →
      IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X))) := by
  classical
  unfold dimension
  exact ⟨fun h i hi ↦ Nat.find_spec (p := fun d ↦ ∀ i : ℕ, d < i →
    IsZero ((Plus.homologyFunctor B i).obj (RF.obj ((Plus.singleFunctor A 0).obj X)))) _
    i (h.trans_lt hi), fun h ↦ Nat.find_min' _ h⟩

/-- `d(X ⊞ Y) ≤ max (d(X), d(Y))`. -/
private lemma dimension_biprod_le (X Y : A) :
    dimension RF N hv (X ⊞ Y) ≤ max (dimension RF N hv X) (dimension RF N hv Y) := by
  apply (dimension_le_iff RF N hv _ _).2
  intro i hi
  let H := Plus.singleFunctor A 0 ⋙ RF ⋙ Plus.homologyFunctor B i
  have hx : IsZero (H.obj X) := (dimension_le_iff RF N hv X _).1 le_rfl i
    (lt_of_le_of_lt (le_max_left _ _) hi)
  have hy : IsZero (H.obj Y) := (dimension_le_iff RF N hv Y _).1 le_rfl i
    (lt_of_le_of_lt (le_max_right _ _) hi)
  rw [IsZero.iff_id_eq_zero]
  have ht := congrArg H.map (biprod.total (X := X) (Y := Y))
  rw [H.map_add, H.map_comp, H.map_comp, H.map_id,
    hx.eq_of_tgt (H.map biprod.fst) 0, hy.eq_of_tgt (H.map biprod.snd) 0,
    zero_comp, zero_comp, zero_add] at ht
  exact ht.symm

/-- `d(X₃) ≤ max (d(X₁) - 1, d(X₂))` for a short exact sequence `0 → X₁ → X₂ → X₃ → 0`. -/
private lemma dimension_shortExact_le (S : ShortComplex A) (hS : S.ShortExact) :
    dimension RF N hv S.X₃ ≤ max (dimension RF N hv S.X₁ - 1) (dimension RF N hv S.X₂) := by
  apply (dimension_le_iff RF N hv _ _).2
  intro i hi
  apply isZero_homology_right_of_shortExact RF S hS i
  · simpa only [Nat.cast_add, Nat.cast_one] using
      (dimension_le_iff RF N hv S.X₁ _).1 le_rfl (i + 1) (by lia)
  · exact (dimension_le_iff RF N hv S.X₂ _).1 le_rfl i (by lia)

variable (P : ObjectProperty A)
  (hP : ∀ X : A, P X ↔ IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)))
  (hmono : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y) (_ : Mono i), P Y)

include hGE hres hP in
private lemma dimension_eq_zero_iff [PreservesFiniteLimits F] (X : A) :
    dimension RF N hv X = 0 ↔ P X := by
  rw [← Nat.le_zero, dimension_le_iff]
  constructor
  · intro h
    apply (hP X).2
    apply isIso_unit_of_isZero_homology_pos F RF α hGE hres X
    intro i hi
    simpa only [Int.toNat_of_nonneg hi.le] using h i.toNat (by lia)
  · intro h i hi
    exact isZero_homology_of_isIso_unit F RF α X ((hP X).1 h) i (by lia)

include hGE hres hP hmono in
private lemma boundedCohomologicalDimension [PreservesFiniteLimits F] :
    DCAG.BoundedCohomologicalDimension (fun X ↦ (dimension RF N hv X : ℕ∞)) := by
  have hmax (a b : ℕ) : ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) b := Nat.mono_cast.map_max
  constructor
  · intro X
    obtain ⟨Y, i, hi, hY⟩ := hmono X
    refine ⟨Y, i, hi, ?_⟩
    simp [(dimension_eq_zero_iff F RF α hGE hres N hv P hP Y).2 hY]
  · intro X Y
    simpa only [hmax] using
      (ENat.natCast_le_natCast.2 (dimension_biprod_le RF N hv X Y))
  · intro S hS
    simpa only [hmax, ENat.natCast_sub, Nat.cast_one] using
      (ENat.natCast_le_natCast.2 (dimension_shortExact_le RF N hv S hS))

end Dimension

section Cycles

omit [HasDerivedCategory A]

/-- Along the exact tail of a complex `K` of objects with `d = 0`, the function `d` drops by at
least one at each step of the cycles. -/
private lemma dimension_cycles_le
    (d : A → ℕ) (hd : DCAG.BoundedCohomologicalDimension (fun X ↦ (d X : ℕ∞)))
    (K : CochainComplex A ℤ) (hK : ∀ i, d (K.X i) = 0)
    (a : ℤ) (hex : ∀ i : ℤ, a < i → K.ExactAt i) :
    ∀ m : ℕ, d (K.cycles (a + m)) ≤ d (K.cycles a) - m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have he := hd.shortExact_le (K.cyclesShortComplex (a + m) (a + m + 1))
      (K.cyclesShortComplex_shortExact (by simp) (hex _ (by lia)))
    simp only [HomologicalComplex.cyclesShortComplex_X₁, HomologicalComplex.cyclesShortComplex_X₂,
      HomologicalComplex.cyclesShortComplex_X₃] at he
    rw [hK, Nat.cast_zero, max_zero, ← ENat.natCast_one, ← ENat.natCast_sub] at he
    have he' := ENat.natCast_le_natCast.1 he
    have hm : a + (m + 1 : ℕ) = a + (m : ℤ) + 1 := by lia
    rw [hm]
    lia

/-- If `d ≤ N` and `K` is a complex of objects with `d = 0` that is exact in degrees `> a`, then
`d(Z^{a + N}(K)) = 0`. -/
private lemma dimension_cycles_eq_zero
    (d : A → ℕ) (hd : DCAG.BoundedCohomologicalDimension (fun X ↦ (d X : ℕ∞)))
    (N : ℕ) (hN : ∀ X, d X ≤ N)
    (K : CochainComplex A ℤ) (hK : ∀ i, d (K.X i) = 0)
    (a : ℤ) (hex : ∀ i : ℤ, a < i → K.ExactAt i) : d (K.cycles (a + N)) = 0 := by
  have h := dimension_cycles_le d hd K hK a hex N
  have h' := hN (K.cycles a)
  lia

end Cycles

include hGE hres in
/-- For left exact `F`, the isomorphism `F ≅ R⁰ F`. -/
private noncomputable def derivedZeroIso [PreservesFiniteLimits F] :
    F ≅ Plus.singleFunctor A 0 ⋙ RF ⋙ Plus.homologyFunctor B 0 := by
  let β := Functor.whiskerRight (Functor.whiskerLeft
    (HomotopyCategory.Plus.singleFunctor A 0) α) (Plus.homologyFunctor B 0)
  have (X : A) : IsIso (β.app X) := isIso_homology_zero_unit F RF α hGE hres X
  have : IsIso β := NatIso.isIso_of_isIso_app β
  exact (Functor.rightDerivedZeroSourceIso F).symm ≪≫ asIso β ≪≫
    Functor.rightDerivedZeroTargetIso RF

include hGE hres in
/-- For left exact `F` and a short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁[0]` computing
`RF`, the map `F(X₂) → F(X₃)` is an epimorphism. -/
private lemma epi_map_of_isIso_unit [PreservesFiniteLimits F]
    (S : ShortComplex A) (hS : S.ShortExact)
    (hX : IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj S.X₁))) :
    Epi (F.map S.g) := by
  obtain ⟨δ, hT'⟩ := exists_distTriang_map_single RF S hS
  have he : Epi ((Plus.singleFunctor A 0 ⋙ RF ⋙ Plus.homologyFunctor B 0).map S.g) :=
    ((Plus.homologyFunctor B 0).homologySequence_epi_shift_map_mor₂_iff _ hT' 0 1 (by lia)).2
      ((isZero_homology_of_isIso_unit F RF α S.X₁ hX 1 (by lia)).eq_of_tgt _ _)
  let e := derivedZeroIso F RF α hGE hres
  have : Epi (F.map S.g ≫ e.hom.app S.X₃) := by
    rw [e.hom.naturality]
    infer_instance
  exact (epi_comp_iff_of_isIso (F.map S.g) (e.hom.app S.X₃)).1 inferInstance

include hGE hres in
/-- For left exact `F`, an acyclic complex `K` whose cycles compute `RF` has acyclic image
`F(K)`. -/
private lemma map_acyclic_of_cycles_computing [PreservesFiniteLimits F]
    (K : CochainComplex A ℤ) (hK : K.Acyclic)
    (hc : ∀ i, IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj (K.cycles i)))) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  refine CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact F K fun i j hij ↦ ?_
  have hS := K.cyclesShortComplex_shortExact hij (hK j)
  have := hS.mono_f
  exact { exact := hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
          mono_f := inferInstanceAs (Mono (F.map _))
          epi_g := epi_map_of_isIso_unit F RF α hGE hres _ hS (hc i) }

section BoundedPreservation

variable (P : ObjectProperty A)
  (hP : ∀ X : A, P X ↔ IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)))
  (d : A → ℕ) (hd : DCAG.BoundedCohomologicalDimension (fun X ↦ (d X : ℕ∞)))
  (hdP : ∀ X, d X = 0 ↔ P X) (N : ℕ) (hN : ∀ X, d X ≤ N)

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
include hP in
/-- The class `P` is closed under isomorphisms. -/
private lemma property_of_iso {X Y : A} (e : X ≅ Y) (hX : P X) : P Y :=
  (hP Y).2 ((NatTrans.isIso_app_iff_of_iso α
    ((HomotopyCategory.Plus.singleFunctor A 0).mapIso e)).1 ((hP X).1 hX))

omit [HasDerivedCategory A] in
include hd hdP in
/-- The class `P` is closed under binary biproducts. -/
private lemma property_biprod (X Y : A) (hX : P X) (hY : P Y) : P (X ⊞ Y) := by
  apply (hdP _).1
  have h := hd.biprod_le X Y
  rw [(hdP X).2 hX, (hdP Y).2 hY, Nat.cast_zero, max_self] at h
  exact Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.1 h)

include hP in
/-- The class `P` contains the zero objects. -/
private lemma property_of_isZero {X : A} (hX : IsZero X) : P X :=
  (hP X).2 <| ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh).map_isZero
    ((HomotopyCategory.Plus.singleFunctor A 0).map_isZero hX)).isIso
    ((Plus.Qh ⋙ RF).map_isZero ((HomotopyCategory.Plus.singleFunctor A 0).map_isZero hX)) _

omit [HasDerivedCategory A] in
include hd hdP hN in
/-- If `K` is a complex with terms in `P` which is exact in degrees `> a`, then its cycles in
degree `a + N` are in `P`. -/
private lemma property_cycles_of_exact_tail (K : CochainComplex A ℤ) (hK : ∀ i, P (K.X i))
    (a : ℤ) (hex : ∀ i : ℤ, a < i → K.ExactAt i) : P (K.cycles (a + N)) :=
  (hdP _).1 (dimension_cycles_eq_zero d hd N hN K (fun i ↦ (hdP _).2 (hK i)) a hex)

include hGE hres hP hd hdP hN in
/-- `F` preserves the acyclicity of complexes with terms in `P`. -/
private lemma map_acyclic_of_bounded_dimension [PreservesFiniteLimits F]
    (K : CochainComplex A ℤ) (hK : K.Acyclic) (hKP : ∀ i, P (K.X i)) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  apply map_acyclic_of_cycles_computing F RF α hGE hres K hK
  intro i
  apply (hP _).1
  have h := property_cycles_of_exact_tail P d hd hdP N hN K hKP (i - N) (fun j _ ↦ hK j)
  rwa [sub_add_cancel] at h

include hGE hres hP hd hdP hN in
/-- `F` preserves quasi-isomorphisms between complexes with terms in `P`. -/
private lemma map_quasiIso_of_bounded_dimension [PreservesFiniteLimits F]
    {K L : CochainComplex A ℤ} (f : K ⟶ L) (hf : QuasiIso f)
    (hK : ∀ i, P (K.X i)) (hL : ∀ i, P (L.X i)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have hc := map_acyclic_of_bounded_dimension F RF α hGE hres P hP d hd hdP N hN
    (CochainComplex.mappingCone f)
      ((CochainComplex.quasiIso_iff_acyclic_mappingCone f).1 hf) (fun i ↦
      property_of_iso F RF α P hP
        (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm
        (property_biprod P d hd hdP _ _ (hK (i + 1)) (hL i)))
  apply (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hc i).isZero_homology.of_iso
    (((HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) i).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso f F)).symm)

include hP hd hdP hN in
/-- If `K` is a complex with terms in `P` which is exact in degrees `> a`, then `τ_{≤ a + N} K` has
terms in `P`. -/
private lemma property_truncLE [PreservesFiniteLimits F]
    (K : CochainComplex A ℤ) (hK : ∀ i, P (K.X i)) (a : ℤ) [K.IsLE a] :
    ∀ i, P ((K.truncLE (a + N)).X i) := by
  intro i
  rcases lt_trichotomy i (a + N) with hi | rfl | hi
  · exact property_of_iso F RF α P hP (K.truncLEXIso (a + N) i hi).symm (hK i)
  · exact property_of_iso F RF α P hP (K.truncLEXIsoCycles (a + N)).symm
      (property_cycles_of_exact_tail P d hd hdP N hN K hK a
        ((CochainComplex.isLE_iff K a).1 inferInstance))
  · exact property_of_isZero F RF α P hP
      ((CochainComplex.isStrictlyLE_iff _ (a + N)).1 inferInstance i hi)

end BoundedPreservation

section Amplitude

variable (P : ObjectProperty A)
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
  (hcomp : ∀ K : CochainComplex A ℤ, (∀ i, P (K.X i)) →
    IsIso (β.app ((HomotopyCategory.quotient A _).obj K)))

/-- If `β` is invertible at a complex `K`, then `Q(F(K)) ≅ R(Q(K))`. -/
private noncomputable def computationIso (K : CochainComplex A ℤ) (hK : ∀ i, P (K.X i)) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      R.obj (DerivedCategory.Q.obj K) :=
  have := hcomp K hK
  ((DerivedCategory.quotientCompQhIso B).app _).symm ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K).symm ≪≫
    asIso (β.app ((HomotopyCategory.quotient A _).obj K)) ≪≫
    R.mapIso ((DerivedCategory.quotientCompQhIso A).app K)

include hcomp in
/-- If complexes with terms in `P` compute `R`, and every object embeds into an object of `P`, then
`R` preserves the lower bound of the degrees in which an object lives. -/
private lemma isGE_of_computing_replacements [P.ContainsZero]
    (hmono : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i)
    (E : DerivedCategory A) (a : ℤ) (hE : E.IsGE a) : (R.obj E).IsGE a := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have : (DerivedCategory.Q.obj K).IsGE a := TStructure.t.isGE_of_iso e.symm a
  have : K.IsGE a := (DerivedCategory.isGE_Q_obj_iff K a).1 inferInstance
  obtain ⟨I, f, hf, hI, _, hIa⟩ :=
    CochainComplex.exists_quasiIso_prop_isStrictlyGE P hmono a K
  have : QuasiIso f := hf
  have : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).IsGE a :=
    inferInstance
  exact TStructure.t.isGE_of_iso
    (computationIso F P R β hcomp I hI ≪≫ R.mapIso ((asIso (DerivedCategory.Q.map f)).symm ≪≫ e)) a

include hcomp in
/-- If complexes with terms in `P` compute `R`, every complex has a replacement with terms in `P`,
and truncations `τ_{≤ a + N}` of such replacements have terms in `P`, then `R` shifts the upper
bound of the degrees in which an object lives by at most `N`. -/
private lemma isLE_of_computing_replacements (N : ℕ)
    (hreplace : ∀ K : CochainComplex A ℤ,
      ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : QuasiIso f), ∀ i, P (L.X i))
    (htrunc : ∀ (K : CochainComplex A ℤ), (∀ i, P (K.X i)) → ∀ a : ℤ, K.IsLE a →
      ∀ i, P ((K.truncLE (a + N)).X i))
    (E : DerivedCategory A) (a : ℤ) (hE : E.IsLE a) : (R.obj E).IsLE (a + N) := by
  let K := DerivedCategory.Q.objPreimage E
  obtain ⟨I, f, hf, hI⟩ := hreplace K
  have : QuasiIso f := hf
  let e : DerivedCategory.Q.obj I ≅ E :=
    (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have : (DerivedCategory.Q.obj I).IsLE a := TStructure.t.isLE_of_iso e.symm a
  have : I.IsLE a := (DerivedCategory.isLE_Q_obj_iff I a).1 inferInstance
  have : I.IsLE (a + N) := CochainComplex.isLE_of_le I a (a + N) (by lia)
  have : (DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (I.truncLE (a + N)))).IsLE (a + N) :=
    inferInstance
  exact TStructure.t.isLE_of_iso
    (computationIso F P R β hcomp _ (htrunc I hI a inferInstance) ≪≫
      R.mapIso (asIso (DerivedCategory.Q.map (I.ιTruncLE (a + N))) ≪≫ e)) (a + N)

end Amplitude

section Canonical

variable (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated]
  (N : ℕ)
  (hLower : ∀ (E : DerivedCategory A) (a : ℤ), E.IsGE a → (R.obj E).IsGE a)
  (hUpper : ∀ (E : DerivedCategory A) (a : ℤ), E.IsLE a → (R.obj E).IsLE (a + N))

include hLower in
/-- If `R` preserves lower bounds, then `Hⁱ(R(τ_{≤ a} E)) → Hⁱ(R(E))` is invertible for `i ≤ a`. -/
private lemma isIso_homology_map_truncLE (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (R.map ((TStructure.t.truncLEι a).app E))) :=
  isIso_homologyMap_mor₁_of_isGE₃ _
    (R.map_distinguished _ (TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E)) i (a + 1)
    (hLower ((TStructure.t.truncGE (a + 1)).obj E) (a + 1) inferInstance) (by lia)

include hUpper in
/-- If `R` shifts upper bounds by at most `N`, then `Hⁱ(R(E)) → Hⁱ(R(τ_{≥ b - N} E))` is invertible
for `i ≥ b`. -/
private lemma isIso_homology_map_truncGE (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (R.map ((TStructure.t.truncGEπ (b - N)).app E))) :=
  isIso_homologyMap_mor₂_of_isLE₁ _ (R.map_distinguished _
    (TStructure.t.triangleLEGE_distinguished (b - N - 1) (b - N) (by lia) E)) i (b - N - 1 + N)
    (hUpper ((TStructure.t.truncLE (b - N - 1)).obj E) (b - N - 1) inferInstance) (by lia)

end Canonical

/-- If every complex is quasi-isomorphic to one with terms in `P`, then every morphism of `D(C)` is
isomorphic to the image of a morphism between complexes with terms in `P`. -/
private lemma exists_arrow_iso_of_acyclic_replacements
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (P : ObjectProperty C)
    (hreplace : ∀ K : CochainComplex C ℤ,
      ∃ (L : CochainComplex C ℤ) (f : K ⟶ L) (_ : QuasiIso f), ∀ i : ℤ, P (L.X i))
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    ∃ (K L : CochainComplex C ℤ) (b : K ⟶ L), (∀ i, P (K.X i)) ∧ (∀ i, P (L.X i)) ∧
      Nonempty (Arrow.mk (DerivedCategory.Q.map b) ≅ Arrow.mk f) := by
  let eX := DerivedCategory.Q.objObjPreimageIso X
  let eY := DerivedCategory.Q.objObjPreimageIso Y
  obtain ⟨K, r, _, hK⟩ := hreplace (DerivedCategory.Q.objPreimage X)
  let eK : DerivedCategory.Q.obj K ≅ X := (asIso (DerivedCategory.Q.map r)).symm ≪≫ eX
  obtain ⟨M, g, s, _, hg⟩ := DerivedCategory.left_fac (eK.hom ≫ f ≫ eY.inv)
  obtain ⟨L, q, _, hL⟩ := hreplace M
  refine ⟨K, L, g ≫ q, hK, hL, ⟨Arrow.isoMk eK
    ((asIso (DerivedCategory.Q.map q)).symm ≪≫ (asIso (DerivedCategory.Q.map s)).symm ≪≫ eY) ?_⟩⟩
  have hf : eK.hom ≫ f = (DerivedCategory.Q.map g ≫ inv (DerivedCategory.Q.map s)) ≫ eY.hom := by
    rw [← hg, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa using hf

/-- A right derived functor computed by the complexes with terms in `P`, which have enough
replacements and are closed under mapping cones, is triangulated. -/
public theorem isTriangulated_of_acyclic_replacements
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.CommShift ℤ] [NatTrans.CommShift α ℤ]
    (P : ObjectProperty C)
    (hPiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)
    (hPsum : ∀ X Y : C, P X → P Y → P (X ⊞ Y))
    (hreplace : ∀ K : CochainComplex C ℤ,
      ∃ (L : CochainComplex C ℤ) (f : K ⟶ L) (_ : QuasiIso f), ∀ i : ℤ, P (L.X i))
    (hcompute : ∀ K : CochainComplex C ℤ, (∀ i : ℤ, P (K.X i)) →
      IsIso (α.app ((HomotopyCategory.quotient _ _).obj K))) : RF.IsTriangulated := by
  have := Localization.essSurj_mapArrow (DerivedCategory.Qh (C := C))
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  apply RF.isTriangulated_of_leftExtension α
  intro X Y f
  obtain ⟨K, L, b, hK, hL, ⟨e⟩⟩ := exists_arrow_iso_of_acyclic_replacements P hreplace f
  let ε : Arrow.mk (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map b)) ≅
      Arrow.mk (DerivedCategory.Q.map b) :=
    Arrow.isoMk ((DerivedCategory.quotientCompQhIso C).app K)
      ((DerivedCategory.quotientCompQhIso C).app L)
      ((DerivedCategory.quotientCompQhIso C).hom.naturality b).symm
  exact ⟨CochainComplex.mappingCone.triangleh b,
    HomotopyCategory.mappingCone_triangleh_distinguished b, hcompute K hK, hcompute L hL,
    hcompute _ fun i ↦ hPiso (HomologicalComplex.homotopyCofiber.XIsoBiprod b i (i + 1) rfl).symm
      (hPsum _ _ (hK (i + 1)) (hL i)),
    ⟨ε ≪≫ e⟩⟩

end Plus

section DerivedFunctor

/-- A full subcategory admitting right resolutions computes the right derived functor
whenever the functor inverts weak equivalences within that subcategory. -/
private lemma hasPointwiseRightDerivedFunctor_and_isIso_of_resolutions
    {C H : Type*} [Category* C] [Category* H]
    (G : C ⥤ H) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] [W.RespectsIso]
    (P : ObjectProperty C)
    (hres : ∀ X, ∃ (Y : C) (_ : P Y) (r : X ⟶ Y), W r)
    (hinv : ∀ {X Y : C} (f : X ⟶ Y), W f → P X → P Y → IsIso (G.map f)) :
    G.HasPointwiseRightDerivedFunctor W ∧
      ∀ {D : Type*} [Category* D] (L : C ⥤ D) [L.IsLocalization W]
        (RG : D ⥤ H) (α : G ⟶ L ⋙ RG) [RG.IsRightDerivedFunctor α W],
        ∀ X : C, P X → IsIso (α.app X) := by
  let Φ := CategoryTheory.LeftDerivedByResolutions.inclusionLocalizerMorphism W P
  have : Φ.IsRightDerivabilityStructure :=
    LocalizerMorphism.isRightDerivabilityStructure_of_resolutions W P hres
  have hderive : Φ.Derives G := fun X Y f hf ↦ hinv f.hom hf X.property Y.property
  exact ⟨hderive.hasPointwiseRightDerivedFunctor,
    fun _ _ RG α _ X hX ↦ hderive.isIso_of_isRightDerivedFunctor α ⟨X, hX⟩⟩

end DerivedFunctor

section ZeroFunctor

/-- A right derived functor of a zero functor is zero, and its unit is invertible. -/
private lemma isIso_and_isZero_of_isRightDerivedFunctor_of_isZero
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    {G : C ⥤ H} (hG : ∀ X, IsZero (G.obj X))
    {W : MorphismProperty C} (L : C ⥤ D) [L.IsLocalization W]
    (RG : D ⥤ H) (α : G ⟶ L ⋙ RG) [RG.IsRightDerivedFunctor α W] :
    IsIso α ∧ ∀ Y, IsZero (RG.obj Y) := by
  have hinv : W.IsInvertedBy G := fun X Y f _ ↦ (hG X).isIso (hG Y) (G.map f)
  have hα := Functor.isIso_of_isRightDerivedFunctor_of_inverts RG α hinv
  have := Localization.essSurj L W
  exact ⟨hα, fun Y ↦ (hG (L.objPreimage Y)).of_iso
    ((RG.mapIso (L.objObjPreimageIso Y)).symm ≪≫ (asIso (α.app (L.objPreimage Y))).symm)⟩

end ZeroFunctor

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

/-- If every object embeds into one computing `RF` and `R⁰ F = 0`, then `F = 0`. -/
private lemma isZero_obj_of_isZero_homology_zero
    (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
    (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ RF)
    (hres : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y), Mono i ∧
      IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Y)))
    (hzero : ∀ X : A, IsZero ((DerivedCategory.Plus.homologyFunctor B 0).obj
      (RF.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)))) (X : A) :
    IsZero (F.obj X) := by
  obtain ⟨Y, i, hi, hY⟩ := hres X
  have hFY : IsZero (F.obj Y) := (hzero Y).of_iso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).app (F.obj Y)).symm ≪≫
      (DerivedCategory.Plus.homologyFunctor B 0).mapIso
        (((Functor.mapSingleFunctorCompQhIso F).app Y).symm ≪≫
          asIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Y)) ≪≫
          RF.mapIso ((Functor.singleFunctorPlusIsoCompQh 0).app Y).symm))
  exact hFY.of_mono (F.map i)

omit [HasDerivedCategory A] [HasDerivedCategory B] in
/-- Applying a zero functor termwise gives a zero object in the homotopy category. -/
private lemma isZero_mapHomotopyCategory_obj_of_isZero
    (F : A ⥤ B) [F.Additive] (hF : ∀ X, IsZero (F.obj X))
    (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    IsZero ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have hK : IsZero ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    exact (hF (K.X i)).eq_of_src _ _
  exact ((HomotopyCategory.quotient B _).map_isZero hK).of_iso
    ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K)

omit [HasDerivedCategory A] in
/-- Let `d` be a bounded function on the objects of `𝒜` that satisfies
`DCAG.BoundedCohomologicalDimension`, as the dimension with respect to a left exact functor does.
Every complex is quasi-isomorphic to one of objects with `d = 0` ([Stacks, Tag 07K6]). -/
private lemma exists_quasiIso_of_bounded_dimension
    (d : A → ℕ)
    (hd : DCAG.BoundedCohomologicalDimension (fun X ↦ (d X : ℕ∞)))
    (N : ℕ) (hN : ∀ X, d X ≤ N) (K : CochainComplex A ℤ) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ ∀ i : ℤ, d (L.X i) = 0 := by
  have hK : DCAG.BoundedCohomologicalDimension.TendsToNegInfty (fun X ↦ (d X : ℕ∞)) K := by
    intro a
    refine ⟨a - N, fun i hi ↦ ⟨d (K.X i), rfl, ?_⟩⟩
    have h := hN (K.X i)
    lia
  obtain ⟨L, f, hf, hL⟩ := hd.exists_quasiIso_forall_eq_zero K hK
  exact ⟨L, f, hf, fun i ↦ by simpa using hL i⟩

/-- If every complex is quasi-isomorphic to one with terms in `P`, and `F` preserves the
quasi-isomorphisms between those, then `RF` exists on `D(𝒜)` and they compute it. -/
private lemma hasRightDerivedFunctor_and_isIso_of_acyclic_replacements
    (F : A ⥤ B) [F.Additive] (P : ObjectProperty A)
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ ∀ i, P (L.X i))
    (hinv : ∀ {K L : CochainComplex A ℤ} (f : K ⟶ L), QuasiIso f →
      (∀ i, P (K.X i)) → (∀ i, P (L.X i)) →
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
      ∀ (RF : DerivedCategory A ⥤ DerivedCategory B)
        (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
          DerivedCategory.Qh ⋙ RF)
        [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))],
        ∀ K : CochainComplex A ℤ, (∀ i, P (K.X i)) →
          IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let I : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
    fun K ↦ ∀ i, P (K.as.X i)
  have : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    infer_instance
  obtain ⟨hG, hcompute⟩ := hasPointwiseRightDerivedFunctor_and_isIso_of_resolutions G W I
    (by
      intro K
      obtain ⟨L, f, hf, hL⟩ := hres K.as
      exact ⟨(HomotopyCategory.quotient A _).obj L, hL,
        (HomotopyCategory.quotient A _).map f,
        (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf⟩)
    (by
      intro K L f hf hK hL
      have hq : QuasiIso f.out := by
        apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
        rwa [HomotopyCategory.quotient_map_out]
      have hF := hinv f.out hq hK hL
      have key : HomotopyCategory.quasiIso B _ ((F.mapHomotopyCategory _).map
          ((HomotopyCategory.quotient A _).map f.out)) := by
        rw [Functor.mapHomotopyCategory_map]
        exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hF
      rw [HomotopyCategory.quotient_map_out] at key
      exact Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) _ key)
  let := hG
  exact ⟨inferInstance, fun RF α _ K hK ↦ hcompute DerivedCategory.Qh RF α _ hK⟩

/-- Let `F` be an additive functor, `P` a class of objects and `n` a natural number. The right
derived functor `RF : D(𝒜) ⥤ D(ℬ)` exists; every complex is quasi-isomorphic to one with terms in
`P`, and such complexes compute `RF`; and `Hⁱ(RF(E))` depends only on `τ_{≤ i} E` and on
`τ_{≥ i - n + 1} E`, so that `RF` keeps lower bounds and raises upper bounds by at most `n - 1`
([Stacks, Tag 07K7]). -/
private abbrev Conclusion (F : A ⥤ B) [F.Additive] (P : ObjectProperty A) (n : ℕ) : Prop :=
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
    (∀ K : CochainComplex A ℤ, ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : QuasiIso f),
      ∀ i : ℤ, P (L.X i)) ∧
    ∀ (RF : DerivedCategory A ⥤ DerivedCategory B)
      (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
        DerivedCategory.Qh ⋙ RF)
      [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))],
      (∀ L : CochainComplex A ℤ, (∀ i : ℤ, P (L.X i)) →
          IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L))) ∧
        ∀ E : DerivedCategory A,
          (∀ a i : ℤ, i ≤ a → IsIso ((DerivedCategory.homologyFunctor B i).map
              (RF.map ((TStructure.t.truncLEι a).app E)))) ∧
            (∀ b i : ℤ, b ≤ i → IsIso ((DerivedCategory.homologyFunctor B i).map
              (RF.map ((TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E)))) ∧
              (∀ a : ℤ, E.IsGE a → (RF.obj E).IsGE a) ∧
                ∀ b : ℤ, E.IsLE b → (RF.obj E).IsLE (b + (n : ℤ) - 1)

/-- `Conclusion F P 0` holds for `F = 0`: every right derived functor is zero with invertible unit,
and every object is right acyclic. -/
private lemma conclusion_of_isZero (F : A ⥤ B) [F.Additive] (P : ObjectProperty A)
    (hP : ∀ X, P X) (hF : ∀ X, IsZero (F.obj X)) : Conclusion F P 0 := by
  have hG (K : HomotopyCategory A (ComplexShape.up ℤ)) :
      IsZero ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj K) :=
    DerivedCategory.Qh.map_isZero (isZero_mapHomotopyCategory_obj_of_isZero F hF K)
  have hinv : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
    fun K L f _ ↦ (hG K).isIso (hG L) _
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts _ hinv
  refine ⟨inferInstance, fun K ↦ ⟨K, 𝟙 K, inferInstance, fun i ↦ hP (K.X i)⟩, ?_⟩
  intro RF α _
  obtain ⟨hα, hRF⟩ := isIso_and_isZero_of_isRightDerivedFunctor_of_isZero hG
    (W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Qh RF α
  refine ⟨fun K _ ↦ inferInstance, fun E ↦ ⟨fun a i _ ↦ ?_, fun b i _ ↦ ?_,
    fun a _ ↦ TStructure.t.isGE_of_isZero (hRF E) a,
    fun b _ ↦ TStructure.t.isLE_of_isZero (hRF E) _⟩⟩
  · have := (hRF _).isIso (hRF _) (RF.map ((TStructure.t.truncLEι a).app E))
    infer_instance
  · have := (hRF _).isIso (hRF _) (RF.map ((TStructure.t.truncGEπ (b - (0 : ℕ) + 1)).app E))
    infer_instance

/-- `Conclusion F P n` holds for `n = N + 1` if every complex is quasi-isomorphic to one with
terms in `P`, if `F` preserves the quasi-isomorphisms between those, and if `τ_{≤ a + N} K` has
terms in `P` for each of them that is exact in degrees `> a`. -/
private lemma conclusion_of_replacements (F : A ⥤ B) [F.Additive] (P : ObjectProperty A)
    [P.ContainsZero] (hPiso : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hPsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
    (hmono : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y) (_ : Mono i), P Y)
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ ∀ i, P (L.X i))
    (hinv : ∀ {K L : CochainComplex A ℤ} (f : K ⟶ L), QuasiIso f →
      (∀ i, P (K.X i)) → (∀ i, P (L.X i)) →
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
    (N : ℕ) (htrunc : ∀ K : CochainComplex A ℤ, (∀ i, P (K.X i)) → ∀ a : ℤ, K.IsLE a →
      ∀ i, P ((K.truncLE (a + N)).X i)) :
    Conclusion F P (N + 1) := by
  obtain ⟨hexists, hcompute⟩ :=
    hasRightDerivedFunctor_and_isIso_of_acyclic_replacements F P hres hinv
  have hreplace (K : CochainComplex A ℤ) :
      ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : QuasiIso f), ∀ i, P (L.X i) :=
    let ⟨L, f, hf, hL⟩ := hres K
    ⟨L, f, hf, hL⟩
  refine ⟨hexists, hreplace, fun R β _ ↦ ?_⟩
  let := Functor.IsRightDerivedFunctor.commShift R β (HomotopyCategory.quasiIso A _) ℤ
  have := Functor.IsRightDerivedFunctor.natTrans_commShift R β (HomotopyCategory.quasiIso A _) ℤ
  have : R.IsTriangulated :=
    isTriangulated_of_acyclic_replacements F R β P hPiso hPsum hreplace (hcompute R β)
  have hLower := isGE_of_computing_replacements F P R β (hcompute R β) fun X ↦ by
    obtain ⟨Y, i, hi, hY⟩ := hmono X
    exact ⟨Y, hY, i, hi⟩
  have hUpper := isLE_of_computing_replacements F P R β (hcompute R β) N hreplace htrunc
  refine ⟨hcompute R β, fun E ↦ ⟨isIso_homology_map_truncLE R hLower E, fun b i hi ↦ ?_,
    hLower E, fun b hb ↦ ?_⟩⟩
  · have h := isIso_homology_map_truncGE R N hUpper E b i hi
    rwa [show b - (N : ℤ) = b - ((N + 1 : ℕ) : ℤ) + 1 by lia] at h
  · have h := hUpper E b hb
    rwa [show b + (N : ℤ) = b + ((N + 1 : ℕ) : ℤ) - 1 by lia] at h

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (P : ObjectProperty A)
  (hP : ∀ X : A, P X ↔ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
    (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj X))
  (hmono : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y) (_ : Mono i), P Y)

omit [PreservesFiniteLimits F] in
include hP hmono in
/-- Let `P` be the class of the right acyclic objects, those `X` for which `X` in degree zero
computes the right derived functor of `F` on `D⁺`, and let every object embed into one of `P`. For
every right derived functor `(RF, α)` on `D⁺`, an object `X` is in `P` if and only if `α` is
invertible at `X`. -/
private lemma iff_isIso_unit (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso A)] (X : A) :
    P X ↔ IsIso (α.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) :=
  (hP X).trans (Functor.computesRightDerived_iff_isIso_unit_of_enough_source_acyclic_objects F
    (fun X ↦ (hmono X).imp fun Y ⟨i, hi, hY⟩ ↦ ⟨i, hi, (hP Y).1 hY⟩) RF α _)

omit [PreservesFiniteLimits F] in
/-- If every object embeds into a right acyclic one, then `RF⁺(X[0])` is in degrees `≥ 0`. -/
private lemma isGE_obj_singleFunctor
    (h : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y), Mono i ∧
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj Y))
    (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso A)] (X : A) :
    (RF.obj ((Plus.singleFunctor A 0).obj X)).IsGE 0 := by
  have : (RF.obj ((HomotopyCategory.Plus.singleFunctor A 0 ⋙ Plus.Qh).obj X)).IsGE 0 :=
    (Functor.isIso_unit_and_isGE_of_enough_source_acyclic_objects F h RF α).2 _ 0
      (inferInstanceAs (CochainComplex.IsGE ((CochainComplex.singleFunctor A 0).obj X) 0))
  exact Plus.TStructure.t.isGE_of_iso
    (RF.mapIso ((Functor.singleFunctorPlusIsoCompQh 0).app X).symm) 0

include hP hmono in
/-- `Conclusion F P n` holds for `n = N + 1` if `Rⁿ F = 0` and `P` is the class of the right acyclic
objects. -/
private lemma conclusion_of_pos (RF' : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (α' : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ RF')
    [RF'.IsRightDerivedFunctor α' (HomotopyCategory.Plus.quasiIso A)]
    (N : ℕ) (hn : ∀ X : A, IsZero ((DerivedCategory.Plus.homologyFunctor B (N + 1 : ℕ)).obj
      (RF'.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)))) :
    Conclusion F P (N + 1) := by
  have hsource (X : A) : ∃ (Y : A) (i : X ⟶ Y), Mono i ∧
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj Y) :=
    (hmono X).imp fun Y ⟨i, hi, hY⟩ ↦ ⟨i, hi, (hP Y).1 hY⟩
  obtain ⟨hpoint, htri, _⟩ :=
    Functor.hasRightDerivedFunctor_of_enough_source_acyclic_objects F hsource
  let R₀ := (F.mapHomotopyCategoryPlus ⋙ Plus.Qh).totalRightDerived
    Plus.Qh (HomotopyCategory.Plus.quasiIso A)
  let α₀ := (F.mapHomotopyCategoryPlus ⋙ Plus.Qh).totalRightDerivedUnit
    Plus.Qh (HomotopyCategory.Plus.quasiIso A)
  have : R₀.IsTriangulated := htri
  let e := Functor.rightDerivedUnique R₀ RF' α₀ α' (HomotopyCategory.Plus.quasiIso A)
  have hu₀ := iff_isIso_unit F P hP hmono R₀ α₀
  have hr₀ (X : A) : ∃ (Y : A) (i : X ⟶ Y), Mono i ∧
      IsIso (α₀.app ((HomotopyCategory.Plus.singleFunctor A 0).obj Y)) :=
    (hmono X).imp fun Y ⟨i, hi, hY⟩ ↦ ⟨i, hi, (hu₀ Y).1 hY⟩
  have hg₀ := isGE_obj_singleFunctor F hsource R₀ α₀
  have hv := isZero_homology_ge F R₀ α₀ hr₀ (N + 1)
    fun X ↦ (hn X).of_iso ((Plus.homologyFunctor B (N + 1 : ℕ)).mapIso (e.app _))
  let d := dimension R₀ (N + 1) hv
  have hd := boundedCohomologicalDimension F R₀ α₀ hg₀ hr₀ (N + 1) hv P hu₀ hmono
  have hdP := dimension_eq_zero_iff F R₀ α₀ hg₀ hr₀ (N + 1) hv P hu₀
  have hdN X : d X ≤ N := (dimension_le_iff R₀ (N + 1) hv X N).2 fun i hi ↦ hv i (by lia) X
  have : P.ContainsZero := ⟨0, isZero_zero A, property_of_isZero F R₀ α₀ P hu₀ (isZero_zero A)⟩
  refine conclusion_of_replacements F P (fun e hX ↦ property_of_iso F R₀ α₀ P hu₀ e hX)
    (property_biprod P d hd hdP) hmono (fun K ↦ ?_)
    (map_quasiIso_of_bounded_dimension F R₀ α₀ hg₀ hr₀ P hu₀ d hd hdP N hdN) N
    (fun K hK a _ ↦ property_truncLE F R₀ α₀ P hu₀ d hd hdP N hdN K hK a)
  obtain ⟨L, f, hf, hL⟩ := exists_quasiIso_of_bounded_dimension d hd N hdN K
  exact ⟨L, f, hf, fun i ↦ (hdP _).1 (hL i)⟩

end DCAG.RightDerivedBoundedDimension

namespace CategoryTheory.Functor

open DCAG.RightDerivedBoundedDimension

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- Let `F : 𝒜 ⥤ ℬ` be a left exact functor of abelian categories, `P` the class of the right
acyclic objects, that is of the `X` such that `X[0]` computes the right derived functor of
`K⁺(𝒜) ⥤ D⁺(ℬ)`, and `RF⁺` a right derived functor of `F` on `D⁺(𝒜)`.  Suppose that every object of
`𝒜` embeds into an object of `P` and that `Rⁿ F = Hⁿ(RF⁺(-[0]))` is zero for some `n : ℕ`.  Then

1. the right derived functor `RF : D(𝒜) ⥤ D(ℬ)` exists;
2. every complex has a quasi-isomorphism into a complex with terms in `P`;
3. every complex with terms in `P` computes `RF`;
4. for `E` in `D(𝒜)` the map `Hⁱ(RF(τ_{≤ a} E)) ⟶ Hⁱ(RF E)` is an isomorphism for `i ≤ a`, the map
   `Hⁱ(RF E) ⟶ Hⁱ(RF(τ_{≥ b - n + 1} E))` is one for `i ≥ b`, and if `E` is in degrees `≥ a` or
   `≤ b`, then `RF E` is in degrees `≥ a` or `≤ b + n - 1`. -/
@[stacks 07K7]
public theorem hasRightDerivedFunctor_of_isZero_rightDerived
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (RF' : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (α' : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ RF')
    [RF'.IsRightDerivedFunctor α' (HomotopyCategory.Plus.quasiIso A)]
    (P : ObjectProperty A)
    (hP : ∀ X : A, P X ↔ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
      (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj X))
    (hmono : ∀ X : A, ∃ (Y : A) (i : X ⟶ Y) (_ : Mono i), P Y)
    (n : ℕ) (hn : ∀ X : A, IsZero ((DerivedCategory.Plus.homologyFunctor B n).obj
      (RF'.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)))) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
      (∀ K : CochainComplex A ℤ, ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : QuasiIso f),
        ∀ i : ℤ, P (L.X i)) ∧
      ∀ (RF : DerivedCategory A ⥤ DerivedCategory B)
        (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
          DerivedCategory.Qh ⋙ RF)
        [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))],
        (∀ L : CochainComplex A ℤ, (∀ i : ℤ, P (L.X i)) →
            IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L))) ∧
          ∀ E : DerivedCategory A,
            (∀ a i : ℤ, i ≤ a → IsIso ((DerivedCategory.homologyFunctor B i).map
                (RF.map ((TStructure.t.truncLEι a).app E)))) ∧
              (∀ b i : ℤ, b ≤ i → IsIso ((DerivedCategory.homologyFunctor B i).map
                (RF.map ((TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E)))) ∧
                (∀ a : ℤ, E.IsGE a → (RF.obj E).IsGE a) ∧
                  ∀ b : ℤ, E.IsLE b → (RF.obj E).IsLE (b + (n : ℤ) - 1) := by
  obtain _ | N := n
  · have hu := iff_isIso_unit F P hP hmono RF' α'
    have hF : ∀ X, IsZero (F.obj X) := isZero_obj_of_isZero_homology_zero F RF' α'
      (fun X ↦ (hmono X).imp fun Y ⟨i, hi, hY⟩ ↦ ⟨i, hi, (hu Y).1 hY⟩) hn
    have hG (K : HomotopyCategory.Plus A) :
        IsZero ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj K) := by
      apply IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι
      exact DerivedCategory.Qh.map_isZero (isZero_mapHomotopyCategory_obj_of_isZero F hF K.obj)
    have := (isIso_and_isZero_of_isRightDerivedFunctor_of_isZero hG
      (W := HomotopyCategory.Plus.quasiIso A) DerivedCategory.Plus.Qh RF' α').1
    exact conclusion_of_isZero F P (fun X ↦ (hu X).2 inferInstance) hF
  · exact conclusion_of_pos F P hP hmono RF' α' N hn

end CategoryTheory.Functor

end
