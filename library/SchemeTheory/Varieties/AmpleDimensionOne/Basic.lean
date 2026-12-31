/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDimensionOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Integral schemes of dimension one

Let `X` be an integral scheme of topological Krull dimension one. If `X` is Noetherian, then every
nonempty open has a finite complement. The local rings at the points other than the generic one have
Krull dimension one.

## Main results

* `DCAG.AlgebraicGeometry.AmpleDimensionOne.finite_compl_of_ne_bot`: complements of nonempty opens
  are finite.
* `DCAG.AlgebraicGeometry.AmpleDimensionOne.ringKrullDim_stalk_eq_one_of_ne_genericPoint`: the
  dimension of the local rings. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.AmpleDimensionOne

attribute [local instance 100] specializationOrder

/-- The Krull dimension of an integral scheme for the specialization order is its topological Krull
dimension. -/
theorem krullDim_eq_topologicalKrullDim (X : Scheme.{u}) [IsIntegral X] :
    Order.krullDim X = topologicalKrullDim X := by
  rw [topologicalKrullDim]
  exact Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)).symm

/-- The points of an integral scheme of topological Krull dimension one have coheight at most one
for the specialization order. -/
theorem coheight_le_one (X : Scheme.{u}) [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (x : X) :
    (Order.coheight x : WithBot ℕ∞) ≤ 1 :=
  calc (Order.coheight x : WithBot ℕ∞) ≤ Order.krullDim X := Order.coheight_le_krullDim x
    _ = 1 := krullDim_eq_topologicalKrullDim X ▸ hdim

/-- On an integral scheme the only irreducible component is the whole space. -/
private theorem eq_univ_of_mem_irreducibleComponents (X : Scheme.{u}) [IsIntegral X]
    {C : Set X} (hC : C ∈ irreducibleComponents X) : C = Set.univ := by
  rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC

/-- The complement of a nonempty open in a Noetherian integral scheme of dimension one is finite. -/
theorem finite_compl_of_ne_bot (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (U : X.Opens) (hU : U ≠ ⊥) :
    ((U : Set X)ᶜ).Finite := by
  obtain ⟨x, hxU⟩ := (Opens.ne_bot_iff_nonempty U).mp hU
  have hgen : genericPoint X ∈ U :=
    (genericPoint_specializes x).mem_open U.2 hxU
  refine DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim.le
    U.2.isClosed_compl ?_
  intro C hC hCsub
  obtain rfl := eq_univ_of_mem_irreducibleComponents X hC
  exact hCsub (Set.mem_univ (genericPoint X)) hgen

/-- The local ring of an integral scheme of dimension one at a point other than the generic one has
Krull dimension one. -/
theorem ringKrullDim_stalk_eq_one_of_ne_genericPoint (X : Scheme.{u}) [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) {x : X} (hx : x ≠ genericPoint X) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  rw [ringKrullDim_stalk_eq_coheight]
  have hlow : (1 : ℕ∞) ≤ Order.coheight x := by
    simpa [show genericPoint X = (⊤ : X) from rfl, Order.coheight_top] using
      Order.coheight_add_one_le (lt_of_le_of_ne le_top hx)
  exact le_antisymm (coheight_le_one X hdim x) (by exact_mod_cast hlow)

end DCAG.AlgebraicGeometry.AmpleDimensionOne

end
