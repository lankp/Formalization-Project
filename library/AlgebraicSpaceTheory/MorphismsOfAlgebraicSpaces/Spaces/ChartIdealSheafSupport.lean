/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealSheafSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.Coherent.HomColimit.IdealPowerSections

/-!
# The support of the sheaf of ideals on a chart

Let `ℐ` be a sheaf of ideals of an algebraic space that is cartesian on affine charts. It induces a
sheaf of ideals on the scheme of every étale chart. A point of the chart is outside its support if
and only if `ℐ` is the whole structure sheaf on an affine open neighbourhood.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-! ### The ideal of an open subset -/

/-- The comparison `Γ(V, ⊤) ⟶ Γ(A, V)` for an open subset `V` of an étale chart `A` is bijective. -/
theorem bijective_openChartTopRingHom (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    Function.Bijective (openChartTopRingHom B S hS X A V) :=
  ConcreteCategory.bijective_of_isIso V.topIso.hom

/-- The ideal of `ℐ` in an open subset `V` of a chart is the unit ideal if and only if `ℐ` is the
whole structure sheaf on the étale chart `V`. -/
theorem openChartIdeal_eq_top_iff (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    openChartIdeal B S hS X N A V = ⊤ ↔ N.obj (op (openChart B S hS X.1 A V)) = ⊤ :=
  Ideal.map_eq_top_of_bijective _ (bijective_openChartTopRingHom B S hS X A V)

/-! ### The support and affine open subsets -/

variable (hN : IsCartesianOnAffineCharts N.toSheafOfModules)

/-- The ideal of `ℐ` in an affine open subset `V` of a chart is the unit ideal if and only if `ℐ` is
the whole structure sheaf on the étale chart `V`. -/
theorem ideal_idealSheafDataOfChart_eq_top_iff (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).affineOpens) :
    (idealSheafDataOfChart B S hS X N hN A).ideal V = ⊤ ↔
      N.obj (op (openChart B S hS X.1 A V.1)) = ⊤ :=
  (congrArg (· = ⊤) (ideal_idealSheafDataOfChart B S hS X N hN A V)).to_iff.trans
    (openChartIdeal_eq_top_iff B S hS X N A V.1)

/-- An affine open subset on which `ℐ` is the whole structure sheaf does not meet the support. -/
theorem disjoint_support_of_chartIdeal_openChart_eq_top (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).affineOpens}
    (h : N.obj (op (openChart B S hS X.1 A V.1)) = ⊤) :
    Disjoint (V.1 : Set (chartScheme A))
      ((idealSheafDataOfChart B S hS X N hN A).support : Set (chartScheme A)) := by
  have htop : (idealSheafDataOfChart B S hS X N hN A).ideal V = ⊤ :=
    (ideal_idealSheafDataOfChart_eq_top_iff B S hS X N hN A V).2 h
  refine Set.disjoint_left.2 fun x hxV hxs ↦ ?_
  have hz : x ∈ (chartScheme A).zeroLocus
      (U := V.1) ((idealSheafDataOfChart B S hS X N hN A).ideal V : Set Γ(chartScheme A, V.1)) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem hxV).1 hxs
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact hz 1 (by simp [htop]) (by rwa [Scheme.basicOpen_one])

/-! ### The points of the support -/

/-- The sheaf of ideals `ℐ` is the whole structure sheaf on the basic open subset of each of its
sections. -/
theorem chartIdeal_openChart_affineBasicOpen_eq_top (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).affineOpens} {f : Γ(chartScheme A, V.1)}
    (hf : f ∈ (idealSheafDataOfChart B S hS X N hN A).ideal V) :
    N.obj (op (openChart B S hS X.1 A ((chartScheme A).affineBasicOpen f).1)) = ⊤ := by
  refine (ideal_idealSheafDataOfChart_eq_top_iff B S hS X N hN A
    ((chartScheme A).affineBasicOpen f)).1 ?_
  rw [← (idealSheafDataOfChart B S hS X N hN A).map_ideal_basicOpen V f]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf)
    ((chartScheme A).toRingedSpace.isUnit_res_basicOpen f)

/-- A point of a chart is outside the support of `ℐ` if and only if `ℐ` is the whole structure sheaf
on an affine open neighbourhood. -/
theorem notMem_support_iff_exists_affineOpen_chartIdeal_eq_top (A : SmallEtale B S hS X.1)
    (x : chartScheme A) :
    x ∉ ((idealSheafDataOfChart B S hS X N hN A).support : Set (chartScheme A)) ↔
      ∃ V : (chartScheme A).affineOpens,
        x ∈ V.1 ∧ N.obj (op (openChart B S hS X.1 A V.1)) = ⊤ := by
  refine ⟨fun hx ↦ ?_, fun ⟨V, hxV, hV⟩ ↦ Set.disjoint_left.1
    (disjoint_support_of_chartIdeal_openChart_eq_top B S hS X N hN A hV) hxV⟩
  obtain ⟨V, hVmem, hxV, -⟩ :=
    Opens.isBasis_iff_nbhd.mp (chartScheme A).isBasis_affineOpens
      (show x ∈ (⊤ : (chartScheme A).Opens) from trivial)
  have hz : x ∉ (chartScheme A).zeroLocus (U := V)
      ((idealSheafDataOfChart B S hS X N hN A).ideal ⟨V, hVmem⟩ :
        Set Γ(chartScheme A, V)) := fun h ↦
    hx ((Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hVmem⟩) hxV).2 h)
  rw [Scheme.mem_zeroLocus_iff] at hz
  push Not at hz
  obtain ⟨f, hfI, hxf⟩ := hz
  exact ⟨(chartScheme A).affineBasicOpen (U := ⟨V, hVmem⟩) f, hxf,
    chartIdeal_openChart_affineBasicOpen_eq_top B S hS X N hN A (SetLike.mem_coe.1 hfI)⟩

/-- A point of a chart is in the complement of the support of `ℐ` if and only if `ℐ` is the whole
structure sheaf on an affine open neighbourhood. -/
theorem mem_support_compl_iff_exists_affineOpen (A : SmallEtale B S hS X.1)
    (x : chartScheme A) :
    x ∈ ((idealSheafDataOfChart B S hS X N hN A).support.compl : (chartScheme A).Opens) ↔
      ∃ V : (chartScheme A).affineOpens,
        x ∈ V.1 ∧ N.obj (op (openChart B S hS X.1 A V.1)) = ⊤ :=
  notMem_support_iff_exists_affineOpen_chartIdeal_eq_top B S hS X N hN A x

end AlgebraicGeometry.Space

end
