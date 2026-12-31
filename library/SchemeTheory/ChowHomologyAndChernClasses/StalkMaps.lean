/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/StalkTransport.lean
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/FlatPullbackPrincipalDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor

/-!
# The stalk map of a closed immersion

## Main results

* `AlgebraicGeometry.IdealSheafData.ker_stalkMap_subschemeι_eq_stalk`: the kernel of the stalk map
  of the closed immersion of the subscheme cut out by an ideal sheaf is the stalk of that ideal
  sheaf.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

namespace AlgebraicGeometry.IdealSheafData

/-- The kernel of the stalk map of the closed immersion of the subscheme cut out by an ideal sheaf
is the stalk of that ideal sheaf. -/
theorem ker_stalkMap_subschemeι_eq_stalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (ξ : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap ξ).hom = stalk I (I.subschemeι.base ξ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (I.subschemeι.base ξ)) isOpen_univ
  rw [← stalk_ker_eq_of_affine_target I.subschemeι ξ U hU hξU, I.ker_subschemeι]

end AlgebraicGeometry.IdealSheafData
