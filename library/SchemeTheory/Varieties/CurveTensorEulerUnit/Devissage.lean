/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# Fibre ranks and closed subsets on an integral scheme

## Main results

* `AlgebraicGeometry.Scheme.Modules.fiberRank_unit_eq_one`: the fibre rank of the structure sheaf is
  one at every point.
* `AlgebraicGeometry.Scheme.Modules.fiberRank_eq_zero_of_notMem_supp`: the fibre rank is zero
  outside the support.
* `AlgebraicGeometry.topologicalKrullDim_le_zero_of_isClosed_of_ne_univ`: a proper closed subset of
  an irreducible space of dimension at most one has dimension at most zero.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open _root_.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The fibre rank of the structure sheaf is one at every point. -/
@[sga "6 I 6.0" "Clause (iii) for schemes"]
theorem fiberRank_unit_eq_one {X : Scheme.{u}} (x : X) :
    fiberRank (_root_.SheafOfModules.unit X.ringCatSheaf) x = 1 :=
  fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank _ 1 x

/-- The fibre rank of a sheaf of modules at a point outside its support is zero. -/
theorem fiberRank_eq_zero_of_notMem_supp {X : Scheme.{u}} (F : X.Modules) (x : X)
    (hx : x ∉ _root_.SheafOfModules.supp F) : fiberRank F x = 0 :=
  fiberRank_eq_zero_of_subsingleton_stalk F x
    (subsingleton_of_forall_eq 0 fun c ↦ by_contra fun hc ↦ hx ⟨c, hc⟩)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

/-- The generic point of an irreducible sober space lies in no proper closed subset. -/
theorem notMem_of_isClosed_of_ne_univ {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [QuasiSober X] (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    genericPoint X ∉ Z := fun hx ↦
  hne (Set.eq_univ_of_univ_subset
    (genericPoint_closure X ▸ closure_minimal (Set.singleton_subset_iff.mpr hx) hZ))

/-- A proper closed subset of an irreducible space of dimension at most one has dimension at most
zero. -/
theorem topologicalKrullDim_le_zero_of_isClosed_of_ne_univ {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 1) (Z : Set X) (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) : topologicalKrullDim Z ≤ 0 := by
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
      le_top := fun _ ↦ Set.subset_univ _ }
  let g := IrreducibleCloseds.map (Subtype.val : Z → X) continuous_subtype_val
  have hg : StrictMono g :=
    IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  have hne' (W : IrreducibleCloseds Z) : g W ≠ ⊤ := by
    intro he
    have hsub : (g W : Set X) ⊆ Z := by
      change closure (Subtype.val '' (W : Set Z)) ⊆ Z
      exact closure_minimal (Subtype.coe_image_subset Z _) hZ
    rw [he] at hsub
    exact hne (Set.eq_univ_of_univ_subset hsub)
  refine Order.krullDim_nonpos_iff_forall_isMin.mpr fun W V hVW ↦ ?_
  have hback := Order.krullDim_le_one_iff_forall_isMin.mp hdim (g W) (hne' W) (hg.monotone hVW)
  by_contra hn
  exact not_lt_of_ge hback (hg (lt_of_le_not_ge hVW hn))

end AlgebraicGeometry

end
