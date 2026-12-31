/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/ExtensionByZeroSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Tactic.Basify
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ExtensionByZeroGenerator
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TotalComplexLocalSections
public import Preliminaries.ModulesOnSites.Sheaf.CoproductSheafification

/-!
# Local sections of a sum of extensions by zero of the structure sheaf

Let `U_α` be a family of opens of a space `T` with a sheaf of rings `O`. Near a point `y`, a section
of `⊕_α j_{U_α!} O_{U_α}` is a finite `O`-linear combination of the generators of the summands whose
opens contain `y`.

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.elemSec`: the generator of a summand as a section of the sum.
* `DCAG.Cohomology.LeftDualPerfect.InSpan`: the sections that are combinations of the generators of
  a finite set of summands.

## Main results

* `DCAG.Cohomology.LeftDualPerfect.exists_nhd_eq_sum_elemSec`: a section is locally such a
  combination.
* `DCAG.Cohomology.LeftDualPerfect.exists_nhd_inSpan_finset`: the same for finitely many sections at
  once.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite ExtensionByZeroModules

universe u

namespace DCAG.Cohomology.LeftDualPerfect

variable {T : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
  {I : Type u} (U : I → Opens T) (c : Cofan fun α ↦ extUnit O (U α))

/-- The generator of the summand `α` of `⊕_α j_{U_α!} O_{U_α}` as a section of the sum over an open
inside `U_α`. It is reducible since it only abbreviates the image of the generator. -/
abbrev elemSec (α : I) {Z : Opens T} (hZ : Z ≤ imTop (U α)) : c.pt.val.obj (op Z) :=
  (c.inj α).val.app (op Z) (res (extUnit O (U α)) hZ (extGen O (U α)))

/-- The generator of a summand restricts to the generator. -/
theorem res_elemSec (α : I) {Z' Z : Opens T} (h : Z' ≤ Z) (hZ : Z ≤ imTop (U α)) :
    res c.pt h (elemSec O U c α hZ) = elemSec O U c α (h.trans hZ) := by
  rw [elemSec, ← map_res, res_res]

/-- Let `v_α` be sections of `j_{U_α!} O_{U_α}` over `Z₁ ∋ y`, and let `S₀` be finite. On some
neighbourhood of `y` the following holds for the `α ∈ S₀`: it is inside `U_α` if `y ∈ U_α`, and
`v_α` vanishes on it otherwise. -/
private theorem exists_nhd_le_or_res_eq_zero {Z₁ : Opens T} (y : T) (hy : y ∈ Z₁)
    (v : ∀ α, (extUnit O (U α)).val.obj (op Z₁)) (S₀ : Finset I) :
    ∃ (Z : Opens T) (hZ : Z ≤ Z₁), y ∈ Z ∧ (∀ α ∈ S₀, y ∈ U α → Z ≤ imTop (U α)) ∧
      ∀ α ∈ S₀, y ∉ U α → res _ hZ (v α) = 0 := by
  have key : ∀ α, ∃ (Zα : Opens T) (h : Zα ≤ Z₁), y ∈ Zα ∧ (y ∈ U α → Zα ≤ imTop (U α)) ∧
      (y ∉ U α → res _ h (v α) = 0) := by
    intro α
    by_cases hα : y ∈ U α
    · exact ⟨Z₁ ⊓ U α, inf_le_left, ⟨hy, hα⟩, fun _ ↦ inf_le_right.trans (imTop_eq _).ge,
        fun h ↦ absurd hα h⟩
    · obtain ⟨Z', h, hy', h0⟩ := exists_res_eq_zero_of_not_mem O (U α) (v α) y hy hα
      exact ⟨Z', h, hy', fun h' ↦ absurd h' hα, fun _ ↦ h0⟩
  choose Zα hZα₁ hyα hin hout using key
  have hZα : ∀ α ∈ S₀, Z₁ ⊓ S₀.inf Zα ≤ Zα α := fun α hα ↦ inf_le_right.trans (Finset.inf_le hα)
  refine ⟨Z₁ ⊓ S₀.inf Zα, inf_le_left, ⟨hy, mem_finset_inf_opens _ _ _ fun α _ ↦ hyα α⟩,
    fun α hα hαU ↦ (hZα α hα).trans (hin α hαU), fun α hα hαU ↦ ?_⟩
  rw [← res_res _ (hZα α hα) (hZα₁ α), hout α hαU, res_zero]

/-- Near each point, a section of a sum of extensions by zero of structure sheaves is a finite
combination of the generators of the summands whose opens contain the point. -/
theorem exists_nhd_eq_sum_elemSec (hc : IsColimit c) {V : Opens T} (s : c.pt.val.obj (op V))
    (y : T) (hy : y ∈ V) :
    ∃ (Z : Opens T) (hZ : Z ≤ V), y ∈ Z ∧ ∃ (S : Finset I) (hS : ∀ α ∈ S, Z ≤ imTop (U α))
      (coef : I → O.obj.obj (op Z)),
        res c.pt hZ s = ∑ α ∈ S.attach, coef α • elemSec O U c α (hS α.1 α.2) := by
  classical
  obtain ⟨Sv, hSv, hsum⟩ :=
    DCAG.SheafOfModules.CoproductSheafification.exists_sieve_sum_inj_of_isColimit O
      (fun α ↦ extUnit O (U α)) hc s
  obtain ⟨Z₁, g, hg, hyZ₁⟩ := hSv y hy
  obtain ⟨S₀, yv₀, hyv⟩ := hsum g hg
  let yv : ∀ α, (extUnit O (U α)).val.obj (op Z₁) := yv₀
  have hyv' : res c.pt (leOfHom g) s = ∑ α ∈ S₀, (c.inj α).val.app (op Z₁) (yv α) := hyv
  obtain ⟨Z, hZ₁, hyZ, hin, hout⟩ := exists_nhd_le_or_res_eq_zero O U y hyZ₁ yv S₀
  let S := S₀.filter fun α ↦ y ∈ U α
  have hS : ∀ α ∈ S, Z ≤ imTop (U α) := fun α hα ↦
    hin α (Finset.mem_filter.1 hα).1 (Finset.mem_filter.1 hα).2
  have hcoef : ∀ α, ∃ e : O.obj.obj (op Z), ∀ hα : α ∈ S,
      res _ hZ₁ (yv α) = e • res (extUnit O (U α)) (hS α hα) (extGen O (U α)) := by
    intro α
    by_cases hα : α ∈ S
    · obtain ⟨e, he⟩ := exists_eq_smul_res_extGen O (U α) (hS α hα) (res _ hZ₁ (yv α))
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  choose coef hcoef using hcoef
  refine ⟨Z, hZ₁.trans (leOfHom g), hyZ, S, hS, coef, ?_⟩
  rw [← res_res _ hZ₁ (leOfHom g), hyv', res_sum,
    ← Finset.sum_filter_add_sum_filter_not S₀ (fun α ↦ y ∈ U α)]
  have h0 : ∑ α ∈ S₀.filter (fun α ↦ ¬ y ∈ U α),
      res c.pt hZ₁ ((c.inj α).val.app (op Z₁) (yv α)) = 0 := Finset.sum_eq_zero fun α hα ↦ by
    obtain ⟨hα₀, hαU⟩ := Finset.mem_filter.1 hα
    rw [← map_res, hout α hα₀ hαU, map_zero]
  rw [h0, add_zero, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← map_res, hcoef α.1 α.2, map_smul]

open Classical in
/-- The generator of the summand `α` over `Z`, and zero when `Z` is not inside `U_α`. -/
def elemSecD (α : I) (Z : Opens T) : c.pt.val.obj (op Z) :=
  if h : Z ≤ imTop (U α) then elemSec O U c α h else 0

/-- The section `elemSecD` is the generator of the summand `α` if `Z` is inside `U_α`. -/
theorem elemSecD_of_le (α : I) {Z : Opens T} (h : Z ≤ imTop (U α)) :
    elemSecD O U c α Z = elemSec O U c α h := dite_eq_left h

/-- The section `elemSecD` of a summand whose open contains `Z` restricts to the one over a smaller
open. -/
theorem res_elemSecD (α : I) {Z' Z : Opens T} (h : Z' ≤ Z) (hZ : Z ≤ imTop (U α)) :
    res c.pt h (elemSecD O U c α Z) = elemSecD O U c α Z' := by
  rw [elemSecD_of_le O U c α hZ, elemSecD_of_le O U c α (h.trans hZ), res_elemSec]

/-- A section over `Z` is in the span of a finite set `S` of summands if the opens of `S` contain
`Z` and the section is an `O(Z)`-combination of the generators of `S`. -/
def InSpan (Z : Opens T) (S : Finset I) (x : c.pt.val.obj (op Z)) : Prop :=
  (∀ α ∈ S, Z ≤ imTop (U α)) ∧
    ∃ coef : I → O.obj.obj (op Z), x = ∑ α ∈ S, coef α • elemSecD O U c α Z

/-- The span grows with the finite set of summands. -/
theorem InSpan.mono {Z : Opens T} {S S' : Finset I} {x : c.pt.val.obj (op Z)}
    (hx : InSpan O U c Z S x) (hSS : S ⊆ S') (hS' : ∀ α ∈ S', Z ≤ imTop (U α)) :
    InSpan O U c Z S' x := by
  classical
  obtain ⟨-, coef, hcoef⟩ := hx
  refine ⟨hS', fun α ↦ if α ∈ S then coef α else 0, ?_⟩
  rw [hcoef, ← Finset.sum_subset hSS (fun α _ hα ↦ by simp [hα])]
  exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]

/-- Restriction maps the span over an open to the span over a smaller one. -/
theorem InSpan.res {Z' Z : Opens T} (h : Z' ≤ Z) {S : Finset I} {x : c.pt.val.obj (op Z)}
    (hx : InSpan O U c Z S x) : InSpan O U c Z' S (res c.pt h x) := by
  obtain ⟨hS, coef, hcoef⟩ := hx
  refine ⟨fun α hα ↦ h.trans (hS α hα), fun α ↦ O.obj.map (homOfLE h).op (coef α), ?_⟩
  rw [hcoef, res_sum]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [res_smul, res_elemSecD O U c α h (hS α hα)]

/-- The zero section is in every span. -/
theorem inSpan_zero {Z : Opens T} {S : Finset I} (hS : ∀ α ∈ S, Z ≤ imTop (U α)) :
    InSpan O U c Z S 0 :=
  ⟨hS, fun _ ↦ 0, by simp⟩

/-- A section of a sum of extensions by zero is, near each point, in the span of finitely many
generators. -/
theorem exists_nhd_inSpan (hc : IsColimit c) {V : Opens T} (s : c.pt.val.obj (op V)) (y : T)
    (hy : y ∈ V) :
    ∃ (Z : Opens T) (hZ : Z ≤ V), y ∈ Z ∧ ∃ S : Finset I, InSpan O U c Z S (res c.pt hZ s) := by
  obtain ⟨Z, hZ, hyZ, S, hS, coef, h⟩ := exists_nhd_eq_sum_elemSec O U c hc s y hy
  refine ⟨Z, hZ, hyZ, S, hS, coef, h.trans ?_⟩
  rw [← Finset.sum_attach S (fun α ↦ coef α • elemSecD O U c α Z)]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [elemSecD_of_le O U c α (hS α.1 α.2)]

/-- Near each point, finitely many sections of a sum of extensions by zero are in the span of
finitely many generators. -/
theorem exists_nhd_inSpan_finset (hc : IsColimit c) {V : Opens T} {ι : Type*} (A : Finset ι)
    (s : ι → c.pt.val.obj (op V)) (y : T) (hy : y ∈ V) :
    ∃ (Z : Opens T) (hZ : Z ≤ V), y ∈ Z ∧ ∃ S : Finset I, (∀ α ∈ S, Z ≤ imTop (U α)) ∧
      ∀ i ∈ A, InSpan O U c Z S (res c.pt hZ (s i)) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨V, le_rfl, hy, ∅, by simp, by simp⟩
  | insert i A hi ih =>
    obtain ⟨Z, hZ, hyZ, S, hS, hA⟩ := ih
    obtain ⟨Z', hZ', hyZ', S', hS'⟩ := exists_nhd_inSpan O U c hc (res c.pt hZ (s i)) y hyZ
    have hall : ∀ α ∈ S ∪ S', Z' ≤ imTop (U α) := by
      intro α hα
      rcases Finset.mem_union.1 hα with h | h
      · exact hZ'.trans (hS α h)
      · exact hS'.1 α h
    refine ⟨Z', hZ'.trans hZ, hyZ', S ∪ S', hall, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [← res_res]
      exact hS'.mono O U c Finset.subset_union_right hall
    · rw [← res_res]
      exact ((hA j hj).res O U c hZ').mono O U c Finset.subset_union_left hall

end DCAG.Cohomology.LeftDualPerfect
