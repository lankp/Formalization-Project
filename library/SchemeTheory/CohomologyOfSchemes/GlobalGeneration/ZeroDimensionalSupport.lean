/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/GlobalGeneration/ZeroDimensionalSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Coherent modules with support of dimension zero

## Main results

* `AlgebraicGeometry.discrete_of_noetherian_topologicalKrullDim_le_zero`: a Noetherian `T₀` space of
  dimension at most zero is discrete.
* `AlgebraicGeometry.exists_open_neighborhood_meets_support_singleton`: if the support of a coherent
  module has dimension at most zero, then every point of the support has a neighbourhood which
  contains no other one.

## References

* [Stacks Project, Tag 0B3J](https://stacks.math.columbia.edu/tag/0B3J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TopologicalSpace.IrreducibleCloseds
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A Noetherian `T₀` space of dimension at most zero is discrete. -/
theorem discrete_of_noetherian_topologicalKrullDim_le_zero
    {Y : Type u} [TopologicalSpace Y] [T0Space Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y ≤ 0) : DiscreteTopology Y := by
  have hclosed (x : Y) : IsClosed {x} :=
    DCAG.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hY x
  have hcomp (x : Y) : irreducibleComponent x = {x} := by
    have hdim : Order.krullDim (IrreducibleCloseds Y) ≤ 0 := hY
    have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp hdim
      ⟨{x}, isIrreducible_singleton, hclosed x⟩
    exact subset_antisymm (hmax (b := ⟨irreducibleComponent x, isIrreducible_irreducibleComponent,
      isClosed_irreducibleComponent⟩) (Set.singleton_subset_iff.mpr mem_irreducibleComponent))
      (Set.singleton_subset_iff.mpr mem_irreducibleComponent)
  have : Finite (irreducibleComponents Y) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite Y := Finite.of_injective
    (fun x : Y ↦ (⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩ :
      irreducibleComponents Y))
    fun x y h ↦ Set.singleton_injective (by
      rw [← hcomp x, ← hcomp y]
      exact congrArg Subtype.val h)
  exact DiscreteTopology.of_finite_of_isClosed_singleton hclosed

/-- If the support of a module on a locally Noetherian scheme has dimension at most zero,
then every point of the support has an open neighbourhood which contains no other point of the
support. -/
theorem exists_open_neighborhood_meets_support_singleton
    {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules)
    (hF : topologicalKrullDim (SheafOfModules.supp F) ≤ 0)
    (x : ↥(SheafOfModules.supp F)) :
    ∃ U : X.Opens, (x.1 : X) ∈ U ∧
      ∀ y : X, y ∈ U → y ∈ SheafOfModules.supp F → y = x.1 := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x.1) (U := ⊤) (by simp)
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  let V : Set (SheafOfModules.supp F) := Subtype.val ⁻¹' (U : Set X)
  have hj : Topology.IsInducing (fun y : V ↦ (⟨y.1.1, y.2⟩ : U)) :=
    (Topology.IsInducing.subtypeVal.of_comp_iff (f := fun y : V ↦ (⟨y.1.1, y.2⟩ : U))).1
      ((Topology.IsInducing.subtypeVal (t := SheafOfModules.supp F)).comp
        (Topology.IsInducing.subtypeVal (t := V)))
  have : NoetherianSpace V := Topology.IsInducing.noetherianSpace (α := U) hj
  have : DiscreteTopology V := discrete_of_noetherian_topologicalKrullDim_le_zero
    (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hF)
  have hV : IsOpen V := U.2.preimage continuous_subtype_val
  have hx : IsOpen ({x} : Set (SheafOfModules.supp F)) := by
    simpa using hV.isOpenEmbedding_subtypeVal.isOpenMap {⟨x, hxU⟩} (isOpen_discrete _)
  obtain ⟨O, hO, hOx⟩ := isOpen_induced_iff.mp hx
  exact ⟨⟨O, hO⟩, hOx.ge (Set.mem_singleton x), fun y hy hyS ↦
    congrArg Subtype.val (hOx.le (show (⟨y, hyS⟩ : SheafOfModules.supp F) ∈ _ from hy))⟩

/-- The elements of the stalk at a point outside the support are zero. -/
private theorem stalk_eq_zero_of_notMem_supp
    {X : Scheme.{u}} {F : X.Modules} {x : X} (hx : x ∉ SheafOfModules.supp F)
    (a : F.presheaf.stalk x) : a = 0 := by
  by_contra hne
  exact hx ⟨a, hne⟩

/-- A module has only the zero section over an open which does not meet its support. -/
lemma subsingleton_sections_of_avoiding_support
    {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)
    (hU : ∀ x : X, x ∈ U → x ∉ SheafOfModules.supp F) :
    Subsingleton (F.presheaf.obj (op U)) := by
  let Fsh : TopCat.Sheaf AddCommGrpCat X := ⟨F.presheaf, F.isSheaf⟩
  refine ⟨fun s t ↦ ?_⟩
  apply TopCat.Presheaf.section_ext Fsh U s t
  intro x hx
  exact ((stalk_eq_zero_of_notMem_supp (hU x hx) _).trans
    (stalk_eq_zero_of_notMem_supp (hU x hx) _).symm)

end AlgebraicGeometry
