/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallerBaseModuleTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeSiteEquivalence

/-!
# Coherent modules on an algebraic space over a smaller base

Let `h : W ⟶ S` be a morphism of the site, `Y` an algebraic space over `S` with a morphism
`φ : Y ⟶ h_W`, and `Y'` the same space over `W`.  The equivalence of the modules on `Y` and on `Y'`
preserves quasi-coherence, finite type and coherence.

## Main results

* `Space.isQuasicoherentOnSite_smallerBaseModules`
* `Space.isFiniteType_smallerBaseModules`
* `Space.isCoherent_smallerBaseModules`

## References

* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS) (Y : AlgebraicSpaces B S hS) (φ : Y.1 ⟶ yoneda.obj (Over.mk h))

/-- The equivalence of modules preserves quasi-coherence. -/
theorem isQuasicoherentOnSite_smallerBaseModules (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : M.IsQuasicoherentOnSite) :
    ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj
      M).IsQuasicoherentOnSite :=
  have := DCAG.SheafOfModules.isDenseSubsite_inverse_of_isContinuous
    (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _) (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
  DCAG.SheafOfModules.isQuasicoherentOnSite_reindex (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _)
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) (hM := hM) M

/-- The equivalence of modules preserves finite type. -/
theorem isFiniteType_smallerBaseModules (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J M.val) :
    PresheafOfModules.IsFiniteType
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J
      ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj M).val :=
  DCAG.SheafOfModules.isFiniteType_reindex (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _)
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) M hM

/-- If `Y'` is locally Noetherian, then the equivalence maps quasi-coherent modules of finite type
to coherent modules. -/
theorem isCoherent_smallerBaseModules
    [Fact (HasEtaleLocalProperty B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (M : Modules.{u, u} B S hS Y.1 Y.2) (hM : M.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J M.val) :
    IsCoherent B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
      (spaceOverSmallerBase B W S hW hS h Y φ).2
      ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj M) :=
  (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B W hW _ _ _).2
    ⟨isQuasicoherentOnSite_smallerBaseModules B W S hW hS h Y φ M hM,
      isFiniteType_smallerBaseModules B W S hW hS h Y φ M hft⟩

end AlgebraicGeometry.Space
