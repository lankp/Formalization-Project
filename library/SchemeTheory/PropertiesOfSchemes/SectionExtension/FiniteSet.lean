/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/FiniteSet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtensionAffineCover.Basic

/-!
# Finite sets in affine nonvanishing loci

## Main results

* `DCAG.SheafOfModules.Invertible.exists_sections_finite_subset_nonvanishingOpen_le_of_isAmple`: for
  an ample module, a finite subset of an open lies in an affine nonvanishing locus, contained in the
  open, of a global section of a positive power ([Stacks, Tag 09NV]).
* `DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_finsetSum_le` and
  `DCAG.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_finsetSum`: the nonvanishing locus of a
  finite sum of global sections.
* `AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_finsetSum`: it is affine if those
  of the summands are.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe u

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : RingedSpace.{u, u}} (M : SheafOfModules.{u} (structureSheafRing X))
  [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of zero is empty. -/
theorem nonvanishingLocus_sectionsOfTop_zero :
    nonvanishingLocus M (sectionsOfTop M 0) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_nonvanishingLocus_sectionsOfTop_iff, map_zero] at hx
  exact hx (Submodule.zero_mem _)

/-- The nonvanishing locus of a finite sum of global sections is contained in the union of those of
the summands. -/
theorem nonvanishingLocus_sectionsOfTop_finsetSum_le {ι : Type*} (t : Finset ι)
    (u : ι → M.val.obj (op (⊤ : Opens X.carrier))) :
    nonvanishingLocus M (sectionsOfTop M (∑ i ∈ t, u i)) ⊆
      ⋃ i ∈ t, nonvanishingLocus M (sectionsOfTop M (u i)) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, nonvanishingLocus_sectionsOfTop_zero]; exact Set.empty_subset _
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine (nonvanishingLocus_sectionsOfTop_add_le M (u a) (∑ i ∈ t, u i)).trans ?_
      refine Set.union_subset
        (fun z hz ↦ Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a t, hz⟩) ?_
      exact ih.trans (Set.iUnion₂_subset fun i hi z hz ↦
        Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hz⟩)

/-- A finite sum of global sections is nonvanishing at a point at which exactly one summand is. -/
theorem mem_nonvanishingLocus_sectionsOfTop_finsetSum {ι : Type*} (t : Finset ι)
    (u : ι → M.val.obj (op (⊤ : Opens X.carrier))) {x : X.carrier} {j : ι} (hj : j ∈ t)
    (hxj : x ∈ nonvanishingLocus M (sectionsOfTop M (u j)))
    (hother : ∀ i ∈ t, i ≠ j → x ∉ nonvanishingLocus M (sectionsOfTop M (u i))) :
    x ∈ nonvanishingLocus M (sectionsOfTop M (∑ i ∈ t, u i)) := by
  classical
  rw [← Finset.add_sum_erase t u hj]
  refine mem_nonvanishingLocus_sectionsOfTop_add M _ _ hxj fun hmem ↦ ?_
  obtain ⟨i, hi, hxi⟩ :=
    Set.mem_iUnion₂.mp (nonvanishingLocus_sectionsOfTop_finsetSum_le M (t.erase j) u hmem)
  exact hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) hxi

end RingedSpace

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules

variable {X : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property M]

/-- The nonvanishing locus of a finite sum of global sections of an invertible module is affine if
those of the summands are. -/
theorem isAffineOpen_nonvanishingOpen_finsetSum {ι : Type*} (t : Finset ι)
    (u : ι → M.val.obj (op (⊤ : _root_.TopologicalSpace.Opens X.carrier)))
    (hu : ∀ i ∈ t,
      IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M (u i)))) :
    IsAffineOpen
      (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M (∑ i ∈ t, u i))) := by
  classical
  induction t using Finset.induction with
  | empty =>
      have hb : nonvanishingOpen (X := X.toRingedSpace) M
          (sectionsOfTop M (∑ i ∈ (∅ : Finset ι), u i)) = ⊥ := by
        refine _root_.TopologicalSpace.Opens.ext ?_
        rw [Finset.sum_empty]
        exact nonvanishingLocus_sectionsOfTop_zero M
      rw [hb]
      exact AlgebraicGeometry.isAffineOpen_bot X
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact isAffineOpen_nonvanishingOpen_add M (u a) (∑ i ∈ t, u i)
        (hu a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.SheafOfModules.Invertible

variable {Y : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property M]

local notation "Mpow[" n "]" => tensorPowerModule' M ((n : ℕ) : ℤ)

local notation "NV[" n ", " s "]" =>
  DCAG.SheafOfModules.nonvanishingOpen (X := Y.toRingedSpace)
    (tensorPowerModule' M ((n : ℕ) : ℤ)) s

/-- Let `M` be an ample module and `T` a finite set of points of an open `W`, none of which
specializes to another. Every point of `T` lies in the nonvanishing locus of a global section of a
positive power of `M` that is affine, contained in `W` and contains no other point of `T`. -/
private lemma exists_sections_isolating (hL : AlgebraicGeometry.Scheme.Modules.IsAmple Y M)
    (T : Finset Y) (hT : ∀ y ∈ T, ∀ z ∈ T, y ⤳ z → z = y) (W : Y.Opens) (hTW : ∀ y ∈ T, y ∈ W)
    (y : T) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Mpow[m].sections, y.1 ∈ NV[m, s] ∧
      (∀ z ∈ T, z ≠ y → z ∉ NV[m, s]) ∧ NV[m, s] ≤ W ∧ IsAffineOpen NV[m, s] := by
  classical
  have hZ : IsClosed (⋃ z ∈ T.erase y, closure ({z} : Set Y)) :=
    isClosed_biUnion_finset fun z _ ↦ isClosed_closure
  have hy : y.1 ∈ (⟨(W : Set Y) ∩ (⋃ z ∈ T.erase y, closure ({z} : Set Y))ᶜ,
      W.isOpen.inter hZ.isOpen_compl⟩ : Y.Opens) := by
    refine ⟨hTW y y.2, fun hmem ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.ne_of_mem_erase hz) (hT z (Finset.mem_of_mem_erase hz) y y.2
      (specializes_iff_mem_closure.mpr hyz)).symm
  obtain ⟨m, hm, s, h1, h2, h3⟩ :=
    exists_sections_mem_nonvanishingOpen_le_of_isAmple M hL _ y.1 hy
  exact ⟨m, hm, s, h1, fun z hz hzy hzs ↦ (h2 hzs).2 (Set.mem_iUnion₂.mpr
    ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, subset_closure rfl⟩), fun z hzs ↦ (h2 hzs).1, h3⟩

/-- Finitely many global sections of positive powers of `M` have the nonvanishing loci of global
sections of one positive power. -/
private lemma exists_sections_common_power {ι : Type*} [Finite ι] (m : ι → ℕ)
    (hm : ∀ i, 1 ≤ m i) (s : ∀ i, Mpow[m i].sections) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∃ u : ι → Mpow[N].val.obj (op (⊤ : _root_.TopologicalSpace.Opens Y.carrier)),
        ∀ i, NV[N, DCAG.SheafOfModules.sectionsOfTop Mpow[N] (u i)] = NV[m i, s i] := by
  let := Fintype.ofFinite ι
  have hN : 0 < ∏ i, m i := Finset.prod_pos fun i _ ↦ hm i
  have hd (i : ι) : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨∏ i, m i, hN, fun i ↦ (sectionsCongr Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property M (Nat.mul_div_cancel' (hd i))
      (sectionPow' M (s i) ((∏ j, m j) / m i))).eval (op ⊤), fun i ↦ ?_⟩
  refine _root_.TopologicalSpace.Opens.ext ?_
  refine (congrArg (DCAG.SheafOfModules.nonvanishingLocus Mpow[∏ j, m j])
    (sectionsOfTop_eval_top_self _ _)).trans ?_
  exact (nonvanishingLocus_sectionsCongr M _ _).trans (nonvanishingLocus_sectionPow' M (s i) _
    ((Nat.one_le_div_iff (hm i)).2 (Nat.le_of_dvd hN (hd i))))

/-- Let `M` be an ample module on a scheme and `E` a finite subset of an open `W`. There is a global
section of a positive power of `M` whose nonvanishing locus is affine, contains `E` and is contained
in `W` ([Stacks, Tag 09NV]). -/
@[stacks 09NV, ega "II 4.5.4"]
theorem exists_sections_finite_subset_nonvanishingOpen_le_of_isAmple
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple Y M)
    {E : Set Y} (hE : E.Finite) (W : Y.Opens) (hEW : E ⊆ W) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (s : Mpow[m].sections),
      IsAffineOpen NV[m, s] ∧ E ⊆ (NV[m, s] : Set Y) ∧ (NV[m, s] : Set Y) ⊆ W := by
  classical
  have hE' : {y | y ∈ E ∧ ∀ z ∈ E, y ⤳ z → z = y}.Finite := hE.subset fun _ hy ↦ hy.1
  let T : Finset Y := hE'.toFinset
  have hT (y : Y) : y ∈ T ↔ y ∈ E ∧ ∀ z ∈ E, y ⤳ z → z = y := hE'.mem_toFinset
  choose m hm s hs using exists_sections_isolating M hL T
    (fun y hy z hz ↦ ((hT y).mp hy).2 z ((hT z).mp hz).1) W fun y hy ↦ hEW ((hT y).mp hy).1
  obtain ⟨N, hN, u, hu⟩ := exists_sections_common_power M m hm s
  refine ⟨N, hN, DCAG.SheafOfModules.sectionsOfTop Mpow[N] (∑ i, u i), ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · refine AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_finsetSum
      Mpow[N] Finset.univ u fun i _ ↦ ?_
    rw [hu i]
    exact (hs i).2.2.2
  · obtain ⟨y, hyE, hxy, hymax⟩ := Topology.exists_maximal_specializes hE hx
    let j : T := ⟨y, (hT y).mpr ⟨hyE, hymax⟩⟩
    refine hxy.mem_open (DCAG.SheafOfModules.isOpen_nonvanishingLocus Mpow[N] _)
      (DCAG.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_finsetSum
        Mpow[N] Finset.univ u (Finset.mem_univ j) ?_ fun i _ hij hi ↦ ?_)
    · exact (hu j).ge (hs j).1
    · exact (hs i).2.1 y j.2 (fun h ↦ hij (Subtype.ext h.symm)) ((hu i).le hi)
  · obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp
      (DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_finsetSum_le Mpow[N] Finset.univ u hx)
    exact (hs i).2.2.1 ((hu i).le hxi)

end DCAG.SheafOfModules.Invertible
