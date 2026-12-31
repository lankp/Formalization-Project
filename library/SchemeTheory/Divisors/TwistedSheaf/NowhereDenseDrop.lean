/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/NowhereDenseDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.Varieties.TwistedSheaf.Dimension

/-!
# Dimension of a nowhere dense support

## Main results

* `AlgebraicGeometry.natDimSupp_lt_natDimSupp_of_isNowhereDense`: a sheaf whose support is nowhere
  dense in that of `𝒢` has a support of smaller dimension, if the dimension for `𝒢` is not zero.
* `AlgebraicGeometry.natDimSupp_lt_natDimSupp_of_isNowhereDense_of_supp_eq_univ`: the same for `𝒢`
  of full support.
-/

@[expose] public section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A coherent sheaf whose support is a nowhere dense subset of `Supp 𝒢` has strictly smaller
support dimension than `𝒢`, if the latter is positive. -/
theorem natDimSupp_lt_natDimSupp_of_isNowhereDense (k : Type u) [Field k] {X : Scheme.{u}}
    [NoetherianSpace X] (f : X ⟶ Spec (.of k)) [IsProper f] (G F : X.Modules)
    (hF : SheafOfModules.IsCoherent F)
    (hsub : SheafOfModules.supp F ⊆ SheafOfModules.supp G)
    (hnd : IsNowhereDense
      ((Subtype.val : SheafOfModules.supp G → X) ⁻¹' SheafOfModules.supp F))
    (hG0 : natDimSupp G ≠ 0) :
    natDimSupp F < natDimSupp G :=
  have := hF.isFiniteType
  toNat_unbotD_topologicalKrullDim_lt_of_isNowhereDense_subspace hsub
    (_root_.SheafOfModules.isClosed_supp F) hnd (topologicalKrullDim_supp_ne_top k f G) hG0

/-- If `𝒢` has full support of positive dimension, then a coherent sheaf with nowhere dense support
has strictly smaller support dimension than `𝒢`. -/
theorem natDimSupp_lt_natDimSupp_of_isNowhereDense_of_supp_eq_univ (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (G F : X.Modules)
    (hF : SheafOfModules.IsCoherent F)
    (hG : SheafOfModules.supp G = Set.univ)
    (hnd : IsNowhereDense (SheafOfModules.supp F))
    (hG0 : natDimSupp G ≠ 0) :
    natDimSupp F < natDimSupp G := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := IsNoetherian.mk
  have := hF.isFiniteType
  have hdimG : natDimSupp G = ((topologicalKrullDim X).unbotD 0).toNat := by
    unfold natDimSupp
    rw [hG, topologicalKrullDim_univ]
  rw [hdimG] at hG0 ⊢
  exact hnd.toNat_unbotD_topologicalKrullDim_lt (_root_.SheafOfModules.isClosed_supp F)
    (topologicalKrullDim_ne_top_of_isProper k f) hG0

end AlgebraicGeometry
