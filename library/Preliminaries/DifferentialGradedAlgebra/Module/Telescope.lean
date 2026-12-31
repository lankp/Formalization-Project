/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Telescope.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a direct proof for sequences of
admissible monomorphisms; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyP
public import Preliminaries.DifferentialGradedAlgebra.Module.Subquotient

/-!
# The telescope of a filtered differential graded module

For a sequence `X₀ → X₁ → ⋯` of differential graded modules, the telescope map is the endomorphism
`1 - shift` of `⨁ᵢ Xᵢ`. If all `Xᵢ → Xᵢ₊₁` are admissible monomorphisms, it is an admissible
monomorphism, and if the `Xᵢ` form an exhaustive filtration of `P`, its cokernel is `P`.

## Main definitions

* `DifferentialGradedModule.telescopeMap`: the telescope map
* `DifferentialGradedModule.toTelescopeCokernel`: the homomorphism from `Xᵢ` to its cokernel

## Main results

* `DifferentialGradedModule.isAdmissibleMono_telescopeMap`: the telescope map of a sequence of
  admissible monomorphisms is an admissible monomorphism
* `DifferentialGradedModule.isAdmissibleShortExact_telescopeMap`: the sequence
  `0 → ⨁ᵢ Xᵢ → ⨁ᵢ Xᵢ → P → 0` of an exhaustive filtration

## References

* [Stacks Project, Tag 09KL](https://stacks.math.columbia.edu/tag/09KL)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {X : ℕ → DifferentialGradedModule.{u, v, w} A}
  (incl : ∀ i, X i ⟶ X (i + 1))

/-- The endomorphism of `⨁ᵢ Xᵢ` that sends `x` in `Xᵢ` to `x - incl x` in `Xᵢ ⊕ Xᵢ₊₁`. -/
def telescopeMap : directSumObj X ⟶ directSumObj X :=
  directSumDesc fun i ↦ directSumInj X i - incl i ≫ directSumInj X (i + 1)

/-- The value of the telescope map on an element of a summand. -/
theorem telescopeMap_toFun_of (i : ℕ) (x : (X i).M) :
    (telescopeMap incl).toFun ((directSumInj X i).toFun x) =
      (directSumInj X i).toFun x - (directSumInj X (i + 1)).toFun ((incl i).toFun x) := by
  exact (directSumDesc_toFun_of _ i x).trans
    (LinearMap.congr_fun (Hom.hom_sub_toFun (directSumInj X i) (incl i ≫ directSumInj X (i + 1))) x)

/-- The telescope map of a sequence of admissible monomorphisms is an admissible monomorphism. -/
theorem isAdmissibleMono_telescopeMap (h : ∀ i, IsAdmissibleMono (incl i)) :
    IsAdmissibleMono (telescopeMap incl) := by
  choose r hr using h
  let ρ : ∀ i, GradedHom (X i) (directSumObj X) := fun i ↦ Nat.rec
    { toFun := 0
      map_smul := fun _ _ ↦ (smul_zero _).symm
      map_grading := fun _ _ _ ↦ zero_mem _ }
    (fun i ρ ↦
      { toFun := (ρ.toFun - (directSumInj X i).toFun) ∘ₗ (r i).toFun
        map_smul := fun x a ↦ by
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, (r i).map_smul, ρ.map_smul,
            (directSumInj X i).map_smul, smul_sub]
        map_grading := fun n x hx ↦
          sub_mem (ρ.map_grading n _ ((r i).map_grading n x hx))
            ((directSumInj X i).map_grading n _ ((r i).map_grading n x hx)) }) i
  have hρ (i : ℕ) (x : (X i).M) :
      (ρ (i + 1)).toFun ((incl i).toFun x) = (ρ i).toFun x - (directSumInj X i).toFun x :=
    congrArg (fun y ↦ (ρ i).toFun y - (directSumInj X i).toFun y) (hr i x)
  refine ⟨GradedHom.directSumDesc ρ, fun z ↦ ?_⟩
  induction z using directSumObj_induction with
  | zero => simp only [map_zero]
  | of i y =>
    rw [telescopeMap_toFun_of, map_sub]
    refine (congrArg₂ (· - ·) (GradedHom.directSumDesc_toFun_of ρ i y)
      (GradedHom.directSumDesc_toFun_of ρ (i + 1) _)).trans ?_
    rw [hρ, sub_sub_cancel]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Modulo the image of the telescope map, an element of `Xᵢ` is equal to an element of `Xⱼ` for all
`j ≥ i`. -/
private theorem exists_sub_mem_range_telescopeMap_of_le {i j : ℕ} (hij : i ≤ j) (x : (X i).M) :
    ∃ y : (X j).M,
    (directSumInj X i).toFun x - (directSumInj X j).toFun y ∈
      LinearMap.range (telescopeMap incl).toFun := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨x, by rw [sub_self]; exact zero_mem _⟩
  | succ j _ ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨(incl j).toFun y, ?_⟩
    rw [← sub_add_sub_cancel _ ((directSumInj X j).toFun y)]
    exact add_mem hy ⟨_, telescopeMap_toFun_of incl j y⟩

/-- Modulo the image of the telescope map, every element of `⨁ᵢ Xᵢ` is equal to an element of a
summand. -/
theorem exists_sub_mem_range_telescopeMap (z : (directSumObj X).M) : ∃ (i : ℕ) (x : (X i).M),
    z - (directSumInj X i).toFun x ∈ LinearMap.range (telescopeMap incl).toFun := by
  induction z using directSumObj_induction with
  | zero => exact ⟨0, 0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | of i x => exact ⟨i, x, by rw [sub_self]; exact zero_mem _⟩
  | add y z hy hz =>
    obtain ⟨i, x, hx⟩ := hy
    obtain ⟨j, x', hx'⟩ := hz
    obtain ⟨y₁, h₁⟩ := exists_sub_mem_range_telescopeMap_of_le incl (le_max_left i j) x
    obtain ⟨y₂, h₂⟩ := exists_sub_mem_range_telescopeMap_of_le incl (le_max_right i j) x'
    refine ⟨max i j, y₁ + y₂, ?_⟩
    convert add_mem (add_mem hx h₁) (add_mem hx' h₂) using 1
    rw [map_add]
    abel

/-- The component in `X₀` of a value of the telescope map. -/
private theorem telescopeMap_toFun_apply_zero (z : ⨁ i, (X i).M) :
    DirectSum.component R ℕ (fun i ↦ (X i).M) 0 ((telescopeMap incl).toFun z) = z 0 := by
  induction z using directSumObj_induction with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | of i x =>
    rw [telescopeMap_toFun_of, map_sub]
    exact sub_eq_self.mpr (DirectSum.of_eq_of_ne (β := fun i ↦ (X i).M) _ _ ((incl i).toFun x)
      (Nat.succ_ne_zero i).symm)
  | add y z hy hz =>
    exact (congrArg _ (map_add _ y z)).trans ((map_add _ _ _).trans (congrArg₂ _ hy hz))

/-- The component in `Xᵢ₊₁` of a value of the telescope map. -/
private theorem telescopeMap_toFun_apply_succ (z : ⨁ i, (X i).M) (i : ℕ) :
    DirectSum.component R ℕ (fun i ↦ (X i).M) (i + 1) ((telescopeMap incl).toFun z) =
      z (i + 1) - (incl i).toFun (z i) := by
  induction z using directSumObj_induction with
  | zero =>
    rw [map_zero, map_zero]
    exact (by rw [map_zero, sub_zero] : (0 : (X (i + 1)).M) = 0 - (incl i).toFun 0)
  | of j x =>
    rw [telescopeMap_toFun_of, map_sub]
    refine congrArg (_ - ·) ?_
    change DirectSum.of (fun i ↦ (X i).M) (j + 1) ((incl j).toFun x) (i + 1) =
      (incl i).toFun (DirectSum.of (fun i ↦ (X i).M) j x i)
    by_cases h : i = j
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by lia), DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add y z hy hz =>
    rw [map_add, map_add, hy, hz]
    exact (sub_add_sub_comm _ _ _ _).trans (congrArg (_ - ·) (map_add _ _ _).symm)

variable {incl}

/-- For a sequence of injective homomorphisms, the image of the telescope map meets every summand in
zero. -/
theorem eq_zero_of_mem_range_telescopeMap (h : ∀ i, Function.Injective (incl i).toFun) {i : ℕ}
    {x : (X i).M}
    (hx : (directSumInj X i).toFun x ∈ LinearMap.range (telescopeMap incl).toFun) : x = 0 := by
  classical
  obtain ⟨(z : ⨁ i, (X i).M), hz⟩ := hx
  have hz0 : z 0 = DirectSum.of (fun i ↦ (X i).M) i x 0 :=
    (telescopeMap_toFun_apply_zero incl z).symm.trans (congrArg _ hz)
  have hzs (j : ℕ) : z (j + 1) - (incl j).toFun (z j) =
      DirectSum.of (fun i ↦ (X i).M) i x (j + 1) :=
    (telescopeMap_toFun_apply_succ incl z j).symm.trans (congrArg _ hz)
  have hlt (j : ℕ) (hj : j < i) : z j = 0 := by
    induction j with
    | zero => rw [hz0, DirectSum.of_eq_of_ne _ _ _ hj.ne]
    | succ j ih =>
      have := hzs j
      rwa [ih (by lia), map_zero, sub_zero, DirectSum.of_eq_of_ne _ _ _ hj.ne] at this
  have hi : z i = x := by
    cases i with
    | zero => rw [hz0, DirectSum.of_eq_same]
    | succ i =>
      have := hzs i
      rwa [hlt i (by lia), map_zero, sub_zero, DirectSum.of_eq_same] at this
  have hge (j : ℕ) (hj : i ≤ j) (h0 : z j = 0) : x = 0 := by
    induction j, hj using Nat.le_induction with
    | base => rw [← hi, h0]
    | succ j hj ih =>
      have := hzs j
      rw [h0, zero_sub, DirectSum.of_eq_of_ne _ _ _ (by lia), neg_eq_zero] at this
      exact ih (h j (this.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ := (Set.finite_mem_finset z.support).bddAbove
  refine hge (max i (j + 1)) (le_max_left _ _) (by_contra fun hne ↦ ?_)
  have := hj ((DFinsupp.mem_support_iff (f := z)).mpr hne)
  lia

variable (incl) in
/-- The homomorphism from `Xᵢ` to the cokernel of the telescope map. -/
def toTelescopeCokernel (i : ℕ) : X i ⟶ (telescopeMap incl).cokernelObj :=
  directSumInj X i ≫ (telescopeMap incl).cokernelπ

/-- If all `Xᵢ → Xᵢ₊₁` are injective, then the `Xᵢ` are submodules of the cokernel of the telescope
map. -/
theorem toTelescopeCokernel_injective (h : ∀ i, Function.Injective (incl i).toFun) (i : ℕ) :
    Function.Injective (toTelescopeCokernel incl i).toFun :=
  (injective_iff_map_eq_zero _).mpr fun _ hx ↦
    eq_zero_of_mem_range_telescopeMap h
      ((Submodule.Quotient.mk_eq_zero (telescopeMap incl).range).mp hx)

variable (incl) in
/-- The homomorphisms from the `Xᵢ` to the cokernel of the telescope map are compatible. -/
theorem toTelescopeCokernel_toFun_incl (i : ℕ) (x : (X i).M) :
    (toTelescopeCokernel incl (i + 1)).toFun ((incl i).toFun x) =
      (toTelescopeCokernel incl i).toFun x :=
  ((Submodule.Quotient.eq (telescopeMap incl).range).mpr ⟨_, telescopeMap_toFun_of incl i x⟩).symm

variable (incl) in
/-- Every element of the cokernel of the telescope map comes from some `Xᵢ`. -/
theorem exists_toTelescopeCokernel_eq (x : (telescopeMap incl).cokernelObj.M) :
    ∃ (i : ℕ) (y : (X i).M), (toTelescopeCokernel incl i).toFun y = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (telescopeMap incl).range x
  obtain ⟨i, y, hy⟩ := exists_sub_mem_range_telescopeMap incl z
  exact ⟨i, y, ((Submodule.Quotient.eq (telescopeMap incl).range).mpr hy).symm⟩

/-- If the `Xᵢ` form an exhaustive filtration of `P`, then `0 → ⨁ᵢ Xᵢ → ⨁ᵢ Xᵢ → P → 0` is an
admissible short exact sequence. -/
theorem isAdmissibleShortExact_telescopeMap {P : DifferentialGradedModule.{u, v, w} A}
    {ι : ∀ i, X i ⟶ P} (hι : ∀ i, Function.Injective (ι i).toFun)
    (hincl : ∀ i x, (ι (i + 1)).toFun ((incl i).toFun x) = (ι i).toFun x)
    (h : ∀ i, IsAdmissibleMono (incl i)) (hexh : ∀ x : P.M, ∃ i y, (ι i).toFun y = x) :
    IsAdmissibleShortExact (telescopeMap incl) (directSumDesc ι) := by
  have hβ (i : ℕ) (x : (X i).M) : (directSumDesc ι).toFun ((directSumInj X i).toFun x) =
      (ι i).toFun x :=
    directSumDesc_toFun_of ι i x
  have hαβ : LinearMap.range (telescopeMap incl).toFun ≤ LinearMap.ker (directSumDesc ι).toFun := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    induction z using directSumObj_induction with
    | zero => simp only [map_zero]
    | of i x => rw [telescopeMap_toFun_of, map_sub, hβ, hβ, hincl, sub_self]
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  refine isAdmissibleShortExact_of_ker_eq_range _ _ (isAdmissibleMono_telescopeMap incl h)
    (fun x ↦ ?_) (le_antisymm (fun z hz ↦ ?_) hαβ)
  · obtain ⟨i, y, rfl⟩ := hexh x
    exact ⟨_, hβ i y⟩
  · obtain ⟨i, x, hx⟩ := exists_sub_mem_range_telescopeMap incl z
    have h0 : x = 0 := hι i (by
      have := hαβ hx
      rw [LinearMap.mem_ker, map_sub, hβ, LinearMap.mem_ker.mp hz, zero_sub, neg_eq_zero] at this
      rw [this, map_zero])
    rwa [h0, map_zero, sub_zero] at hx

/-- For a filtration `F` of `P` as in property (P), `0 → ⨁ᵢ Fᵢ → ⨁ᵢ Fᵢ → P → 0` is an admissible
short exact sequence. -/
@[stacks 09KL]
theorem PropertyPFiltration.isAdmissibleShortExact_telescopeMap
    {P : DifferentialGradedModule.{u, v, w} A}
    (F : PropertyPFiltration P) : IsAdmissibleShortExact (telescopeMap F.incl)
      (directSumDesc F.ι) :=
  DifferentialGradedModule.isAdmissibleShortExact_telescopeMap F.injective F.incl_comp F.admissible
    F.exhaustive

end DifferentialGradedModule
