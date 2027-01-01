/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiAffineNonvanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic

/-!
# Nonvanishing loci on a quasi-affine scheme that contain a given finite set

Let `L` be an invertible module on a quasi-affine scheme `X` such that every point lies in the
nonvanishing locus of some global section.  For a finite set `E` in an open `W` there is a global
section `s` of `L` with `E ⊆ X_s ⊆ W`, as in [Stacks, Tag 0F20].

## Main definitions

* `DCAG.SheafOfModules.sectionsOfTop`: the compatible family of an element of `Γ(X, L)`.

## Main results

* `AlgebraicGeometry.Scheme.exists_basicOpen_subset_of_finite_of_isQuasiAffine`: the statement for
  `L = 𝒪_X`, by prime avoidance.
* `AlgebraicGeometry.Scheme.exists_mem_basicOpen_notMem_of_not_specializes`: the basic open of a
  function separates two points of which the second does not specialize to the first.
* `DCAG.SheafOfModules.exists_notMem_maximalIdeal_smul_top_of_isInvertible`: an invertible module
  has a nonvanishing section on some neighbourhood of every point.
* `AlgebraicGeometry.Scheme.Modules.exists_sections_finite_subset_nonvanishingOpen`: the statement
  above.

## References

* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpGerm grpStalk)

universe u

namespace Topology

/-- In a finite subset of a T0 space, every point specializes to a point that is maximal for
specialization in the subset. -/
theorem exists_maximal_specializes {X : Type u} [TopologicalSpace X] [T0Space X]
    {E : Set X} (hE : E.Finite) {x : X} (hx : x ∈ E) :
    ∃ y ∈ E, x ⤳ y ∧ ∀ z ∈ E, y ⤳ z → z = y := by
  classical
  have mem : ∀ w v, v ∈ hE.toFinset.filter (fun v ↦ w ⤳ v) ↔ v ∈ E ∧ w ⤳ v := fun w v ↦ by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  obtain ⟨y, hyT, hymin⟩ := (hE.toFinset.filter (fun v ↦ x ⤳ v)).exists_min_image
    (fun w ↦ (hE.toFinset.filter (fun v ↦ w ⤳ v)).card)
    ⟨x, (mem x x).2 ⟨hx, specializes_rfl⟩⟩
  rw [mem] at hyT
  refine ⟨y, hyT.1, hyT.2, fun z hz hyz ↦ ?_⟩
  have heq := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ (mem y v).2 ⟨((mem z v).1 hv).1, hyz.trans ((mem z v).1 hv).2⟩)
    (hymin z ((mem x z).2 ⟨hz, hyT.2.trans hyz⟩))
  have hyz' : z ⤳ y := by
    refine ((mem z y).1 ?_).2
    rw [heq]
    exact (mem y y).2 ⟨hyT.1, specializes_rfl⟩
  exact ((hyz.antisymm hyz').eq).symm

end Topology

namespace DCAG.SheafOfModules

section LocalAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- For a module `M` over a local ring, `r • m` is not in `𝔪 M` if and only if `r` is a unit and `m`
is not in `𝔪 M`. -/
theorem smul_notMem_maximalIdeal_smul_top_iff (r : R) (m : M) :
    r • m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ↔
      IsUnit r ∧ m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  constructor
  · intro h
    refine ⟨IsLocalRing.notMem_maximalIdeal.mp fun hr ↦ h ?_,
      fun hm ↦ h (Submodule.smul_mem _ r hm)⟩
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rintro ⟨⟨u, rfl⟩, hm⟩ h
    exact hm (by simpa [smul_smul] using Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) h)

/-- If `a` is not in `𝔪 M` and `b` is, then `a + b` is not. -/
theorem notMem_maximalIdeal_smul_top_add (a b : M)
    (ha : a ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))
    (hb : b ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    a + b ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := fun h ↦ by
  refine ha ?_
  have hab : a = (a + b) - b := by abel
  rw [hab]
  exact Submodule.sub_mem _ h hb

end LocalAlgebra

section AnyRingSheaf

variable {T : TopCat.{u}}
  {R : CategoryTheory.Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  (M : SheafOfModules.{u} R)

/-- The compatible family of the restrictions of a section over `⊤`, for a sheaf of modules over a
sheaf of rings on a space. -/
noncomputable def sectionsOfTopOfRingSheaf (m : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk
    (fun W ↦ (M.val.presheaf.map (homOfLE (le_top (a := W.unop))).op) m)
    (fun {W₁ _} f ↦
      (Functor.map_comp_apply M.val.presheaf (homOfLE (le_top (a := W₁.unop))).op f m).symm)

/-- The family of `m` has the value `m` over `⊤`. -/
@[simp]
theorem sectionsOfTopOfRingSheaf_eval_top (m : M.val.obj (op ⊤)) :
    (sectionsOfTopOfRingSheaf M m).eval (op ⊤) = m :=
  Functor.map_id_apply M.val.presheaf (op ⊤) m

/-- A family of sections is determined by its value over `⊤`. -/
theorem sections_ext_of_eval_top {s t : M.sections} (h : s.eval (op ⊤) = t.eval (op ⊤)) :
    s = t :=
  PresheafOfModules.sections_ext _ _ fun W ↦ by
    rw [← PresheafOfModules.sections_property s (homOfLE (le_top (a := W.unop))).op,
      ← PresheafOfModules.sections_property t (homOfLE (le_top (a := W.unop))).op]
    exact congrArg _ h

end AnyRingSheaf

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- The compatible family of the restrictions of a section over `⊤`, for a module on a ringed space.
-/
noncomputable def sectionsOfTop (m : L.val.obj (op ⊤)) : L.sections :=
  sectionsOfTopOfRingSheaf L m

/-- The family of `m` has the value `m` over `⊤`. -/
@[simp]
theorem sectionsOfTop_eval_top (m : L.val.obj (op ⊤)) :
    (sectionsOfTop L m).eval (op ⊤) = m :=
  sectionsOfTopOfRingSheaf_eval_top L m

/-- The germ of a function at a point is a unit if and only if the point is in the basic open of the
function. -/
theorem isUnit_ringGerm_iff_mem_basicOpen {U : Opens X.carrier} (g : X.presheaf.obj (op U))
    (x : X.carrier) (hx : x ∈ U) :
    IsUnit (ringGerm X x U hx g) ↔ x ∈ X.basicOpen g :=
  (X.mem_basicOpen g x hx).symm

/-- A point is in the basic open of a finite product if and only if it is in that of every factor.
-/
theorem mem_basicOpen_prod_iff {U : Opens X.carrier} {ι : Type*} (s : Finset ι)
    (f : ι → X.presheaf.obj (op U)) (x : X.carrier) (hx : x ∈ U) :
    x ∈ X.basicOpen (∏ i ∈ s, f i) ↔ ∀ i ∈ s, x ∈ X.basicOpen (f i) := by
  rw [← isUnit_ringGerm_iff_mem_basicOpen _ x hx, map_prod]
  refine ⟨fun h i hi ↦ (isUnit_ringGerm_iff_mem_basicOpen (f i) x hx).mp
      (isUnit_of_dvd_unit
        (Finset.dvd_prod_of_mem (fun j ↦ ringGerm X x U hx (f j)) hi) h), fun h ↦ ?_⟩
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i hi ↦ ?_
  exact (isUnit_ringGerm_iff_mem_basicOpen (f i) x hx).mpr (h i hi)

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of a family of sections is that of its value over `⊤`. -/
theorem nonvanishingLocus_sectionsOfTop_eval (s : L.sections) :
    nonvanishingLocus L (sectionsOfTop L (s.eval (op ⊤))) = nonvanishingLocus L s := by
  unfold nonvanishingLocus
  rw [sectionsOfTop_eval_top]

/-- A point `x` is in the nonvanishing locus of `m` if and only if the germ of `m` is not in `𝔪_x
L_x`. -/
theorem mem_nonvanishingLocus_sectionsOfTop_iff (m : L.val.obj (op ⊤)) (x : X.carrier) :
    x ∈ nonvanishingLocus L (sectionsOfTop L m) ↔
      grpGerm X L.val x ⊤ (Opens.mem_top x) m ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
  rw [show x ∈ nonvanishingLocus L (sectionsOfTop L m) ↔
      grpGerm X L.val x ⊤ (Opens.mem_top x) ((sectionsOfTop L m).eval (op ⊤)) ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) from Iff.rfl,
    sectionsOfTop_eval_top]

/-- The nonvanishing locus of `g • m` is the intersection of the basic open of `g` with that of `m`.
-/
theorem mem_nonvanishingLocus_sectionsOfTop_smul (g : X.presheaf.obj (op ⊤))
    (m : L.val.obj (op ⊤)) (x : X.carrier) :
    x ∈ nonvanishingLocus L (sectionsOfTop L (g • m)) ↔
      x ∈ X.basicOpen g ∧ x ∈ nonvanishingLocus L (sectionsOfTop L m) := by
  rw [mem_nonvanishingLocus_sectionsOfTop_iff, mem_nonvanishingLocus_sectionsOfTop_iff,
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul X L.val x ⊤ (Opens.mem_top x)
      g m,
    smul_notMem_maximalIdeal_smul_top_iff]
  exact and_congr_left' (isUnit_ringGerm_iff_mem_basicOpen g x (Opens.mem_top x))

/-- A sum `∑ eᵢ • mᵢ` does not vanish at `x` if one summand `e_j • m_j` does not and all other `eᵢ`
vanish at `x`. -/
theorem mem_nonvanishingLocus_sectionsOfTop_sum {ι : Type*} (s : Finset ι)
    (e : ι → X.presheaf.obj (op ⊤)) (m : ι → L.val.obj (op ⊤)) (x : X.carrier) {j : ι}
    (hj : j ∈ s) (hxj : x ∈ nonvanishingLocus L (sectionsOfTop L (e j • m j)))
    (hother : ∀ i ∈ s, i ≠ j → x ∉ X.basicOpen (e i)) :
    x ∈ nonvanishingLocus L (sectionsOfTop L (∑ i ∈ s, e i • m i)) := by
  classical
  rw [mem_nonvanishingLocus_sectionsOfTop_iff] at hxj ⊢
  rw [← Finset.add_sum_erase s _ hj, map_add]
  refine notMem_maximalIdeal_smul_top_add _ _ hxj ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul X L.val x ⊤ (Opens.mem_top
    x) (e i) (m i)]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  by_contra hu
  exact hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    ((isUnit_ringGerm_iff_mem_basicOpen (e i) x (Opens.mem_top x)).mp
      (IsLocalRing.notMem_maximalIdeal.mp hu))

/-- An invertible module has a nonvanishing section on some neighbourhood of every point. -/
theorem exists_notMem_maximalIdeal_smul_top_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    ∃ (W : Opens X.carrier) (hx : x ∈ W) (a : L.val.obj (op W)),
      grpGerm X L.val x W hx a ∉
        IsLocalRing.maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  obtain ⟨W, hxW, a, b, hab⟩ := exists_tensorPairing_eq_unitSection ψ x
  exact ⟨W, hxW, a, notMem_smul_of_tmul_eq_one (stalkPairing ψ x) _ _
    (bijective_smul_germ_of_tensorPairing_eq_unitSection ψ a b hab x hxW).1⟩

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme

/-- A point is in the basic open of a global function if and only if the function is not in the
prime ideal of the image of the point in `Spec Γ(X, ⊤)`. -/
theorem mem_basicOpen_iff_notMem_toSpecΓ (X : Scheme.{u}) (r : Γ(X, ⊤)) (x : X) :
    x ∈ X.basicOpen r ↔ r ∉ (X.toSpecΓ.base x).asIdeal := by
  rw [← X.toSpecΓ_preimage_basicOpen r]
  exact PrimeSpectrum.mem_basicOpen r _

/-- Let `E ⊆ W` be finite. If every point of `E` is in the basic open of a global function that lies
in `W`, then one such basic open contains `E`. -/
theorem exists_basicOpen_subset_of_finite {X : Scheme.{u}} {E : Set X} (hE : E.Finite)
    (W : X.Opens)
    (hb : ∀ x ∈ E, ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧ X.basicOpen r ≤ W) :
    ∃ g : Γ(X, ⊤), E ⊆ X.basicOpen g ∧ X.basicOpen g ≤ W := by
  obtain ⟨g, hgI, hg⟩ := exists_mem_forall_notMem_of_forall_not_le
    (hE.image fun x ↦ (X.toSpecΓ.base x).asIdeal)
    (by rintro _ ⟨x, -, rfl⟩; exact (X.toSpecΓ.base x).isPrime)
    (I := Ideal.span {r | X.basicOpen r ≤ W}) (by
      rintro _ ⟨x, hx, rfl⟩ hle
      obtain ⟨r, hr, hrW⟩ := hb x hx
      exact (X.mem_basicOpen_iff_notMem_toSpecΓ _ _).mp hr (hle (Ideal.subset_span hrW)))
  refine ⟨g, fun x hx ↦ (X.mem_basicOpen_iff_notMem_toSpecΓ _ _).mpr (hg _ ⟨x, hx, rfl⟩),
    fun y hy ↦ by_contra fun hyW ↦ (X.mem_basicOpen_iff_notMem_toSpecΓ _ _).mp hy
      (Ideal.span_le.mpr (fun r (hr : _ ≤ W) ↦ by_contra fun h ↦ hyW (hr ?_)) hgI)⟩
  exact (X.mem_basicOpen_iff_notMem_toSpecΓ _ _).mpr h

/-- On a quasi-affine scheme, a finite set in an open `W` lies in the basic open of a global
function that is contained in `W`. -/
theorem exists_basicOpen_subset_of_finite_of_isQuasiAffine (X : Scheme.{u}) [X.IsQuasiAffine]
    {E : Set X} (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ W) :
    ∃ g : Γ(X, ⊤), E ⊆ X.basicOpen g ∧ X.basicOpen g ≤ W :=
  exists_basicOpen_subset_of_finite hE W fun x hx ↦ by
    obtain ⟨_, ⟨rx, _, rfl⟩, hxr, hrW⟩ :=
      Opens.isBasis_iff_nbhd.mp (IsQuasiAffine.isBasis_basicOpen X) (hEW hx)
    exact ⟨rx, hxr, hrW⟩

/-- On a quasi-affine scheme, if `y` does not specialize to `x`, then the basic open of some global
function contains `x` and not `y`. -/
theorem exists_mem_basicOpen_notMem_of_not_specializes (X : Scheme.{u}) [X.IsQuasiAffine]
    {x y : X} (h : ¬ y ⤳ x) :
    ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧ y ∉ X.basicOpen r := by
  have hx : x ∈ (⟨(closure {y})ᶜ, isClosed_closure.isOpen_compl⟩ : X.Opens) := by
    simpa [specializes_iff_mem_closure] using h
  obtain ⟨_, ⟨r, _, rfl⟩, hxr, hrU⟩ :=
    Opens.isBasis_iff_nbhd.mp (IsQuasiAffine.isBasis_basicOpen X) hx
  refine ⟨r, hxr, fun hy ↦ ?_⟩
  exact (hrU hy) (subset_closure rfl)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules

variable (Y : Scheme.{u})

/-- Let `T` be a finite set of points of a quasi-affine scheme, none of which specializes to
another. Every point `y` of `T` is the only point of `T` in the basic open of some global function.
-/
private lemma exists_basicOpen_isolating [Y.IsQuasiAffine] (T : Finset Y)
    (hT : ∀ y ∈ T, ∀ z ∈ T, y ⤳ z → z = y) (y : T) :
    ∃ e : Γ(Y, ⊤), y.1 ∈ Y.basicOpen e ∧ ∀ z ∈ T, z ≠ y → z ∉ Y.basicOpen e := by
  classical
  choose r hr using fun z : T.erase y.1 ↦ Y.exists_mem_basicOpen_notMem_of_not_specializes
    (x := y.1) (y := z.1) fun h ↦ (Finset.ne_of_mem_erase z.2)
      (hT z.1 (Finset.mem_of_mem_erase z.2) y y.2 h).symm
  have hmem (x : Y) : x ∈ Y.basicOpen (∏ z, r z) ↔ ∀ z ∈ Finset.univ, x ∈ Y.basicOpen (r z) :=
    DCAG.SheafOfModules.mem_basicOpen_prod_iff (X := Y.toRingedSpace) _ _ x (Opens.mem_top x)
  exact ⟨∏ z, r z, (hmem y).mpr fun z _ ↦ (hr z).1, fun z hz hzy h ↦
    (hr ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩).2 ((hmem z).mp h _ (Finset.mem_univ _))⟩

/-- Let `L` be an invertible module on a quasi-affine scheme `Y` such that every point is in the
nonvanishing locus of some global section. For a finite set `E` in an open `W` there is a global
section of `L` whose nonvanishing locus contains `E` and is contained in `W` ([Stacks, Tag 0F20]).
-/
@[stacks 0F20 "for a module generated by global sections, without affineness of the locus"]
theorem exists_sections_finite_subset_nonvanishingOpen [Y.IsQuasiAffine]
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property L]
    (hgen : ∀ y : Y, ∃ s : L.sections, y ∈ nonvanishingLocus (X := Y.toRingedSpace) L s)
    {E : Set Y} (hE : E.Finite) (W : Y.Opens) (hEW : E ⊆ W) :
    ∃ s : L.sections,
      E ⊆ nonvanishingOpen (X := Y.toRingedSpace) L s ∧
      nonvanishingOpen (X := Y.toRingedSpace) L s ≤ W := by
  classical
  obtain ⟨g, hEg, hgW⟩ := Y.exists_basicOpen_subset_of_finite_of_isQuasiAffine hE W hEW
  have hE' : {y | y ∈ E ∧ ∀ z ∈ E, y ⤳ z → z = y}.Finite := hE.subset fun _ hy ↦ hy.1
  let T : Finset Y := hE'.toFinset
  have hT (y : Y) : y ∈ T ↔ y ∈ E ∧ ∀ z ∈ E, y ⤳ z → z = y := hE'.mem_toFinset
  choose e he he' using exists_basicOpen_isolating Y T
    fun y hy z hz ↦ ((hT y).mp hy).2 z ((hT z).mp hz).1
  have hgen' (y : Y) : ∃ m : L.val.obj (op ⊤),
      y ∈ nonvanishingLocus (X := Y.toRingedSpace) L (sectionsOfTop L m) := by
    obtain ⟨s, hs⟩ := hgen y
    exact ⟨s.eval (op ⊤), (nonvanishingLocus_sectionsOfTop_eval (X := Y.toRingedSpace) L s).ge hs⟩
  choose m hm using hgen'
  let g₀ : Y.toRingedSpace.presheaf.obj (op ⊤) := g
  refine ⟨sectionsOfTop L (g₀ • ∑ y, e y • m y.1), fun x hx ↦ ?_, fun x hx ↦ hgW
    ((mem_nonvanishingLocus_sectionsOfTop_smul (X := Y.toRingedSpace) L g₀ _ x).mp hx).1⟩
  obtain ⟨y, hyE, hxy, hymax⟩ := Topology.exists_maximal_specializes hE hx
  let j : T := ⟨y, (hT y).mpr ⟨hyE, hymax⟩⟩
  refine hxy.mem_open (DCAG.SheafOfModules.isOpen_nonvanishingLocus (X := Y.toRingedSpace) L _)
    ((mem_nonvanishingLocus_sectionsOfTop_smul (X := Y.toRingedSpace) L g₀ _ y).mpr
      ⟨hEg hyE, ?_⟩)
  exact mem_nonvanishingLocus_sectionsOfTop_sum (X := Y.toRingedSpace) L Finset.univ e
    (fun y ↦ m y.1) y (Finset.mem_univ j)
    ((mem_nonvanishingLocus_sectionsOfTop_smul (X := Y.toRingedSpace) L (e j) (m y) y).mpr
      ⟨he j, hm y⟩) fun i _ hij ↦ he' i y j.2 fun h ↦ hij (Subtype.ext h.symm)

end AlgebraicGeometry.Scheme.Modules
