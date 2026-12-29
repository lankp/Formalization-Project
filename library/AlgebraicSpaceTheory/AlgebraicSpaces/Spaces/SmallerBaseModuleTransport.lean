/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallerBaseModuleTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageCoherence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseCohomology
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Modules on an algebraic space over a smaller base scheme

Let `h : W ⟶ S` be a morphism of a big fppf site, `Y` an algebraic space over `S` with a morphism
`φ : Y ⟶ W`, and `Y'` the corresponding algebraic space over `W` (Stacks 04SG,
`AlgebraicGeometry.Space.spaceOverSmallerBase`). The equivalence
`AlgebraicGeometry.Space.smallerBaseModulesEquivalence` between the modules on `Y` and on `Y'` is
restriction along an equivalence of ringed sites; this file records that it is compatible with
the module structure the twisted Euler characteristics use: it commutes with tensor products and
integer tensor powers, and preserves invertibility, quasi-coherence and finite type, hence
coherence.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_smallerBaseModules` and
  `AlgebraicGeometry.Space.isFiniteType_smallerBaseModules`: quasi-coherence and finite type are
  preserved.
* `AlgebraicGeometry.Space.isCoherent_smallerBaseModules`: so is coherence, on a locally
  Noetherian space.

## References

* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS) (Y : AlgebraicSpaces B S hS) (φ : Y.1 ⟶ yoneda.obj (Over.mk h))

/-- The continuity of `AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalence`, at the spelling
of the topologies as projections of the small étale ringed sites, which instance search does not
unfold. -/
instance smallerBaseSmallEtaleEquivalence_functor_isContinuous_ringedSite :
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).functor.IsContinuous
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J
      (smallEtaleRingedSite B S hS Y.1 Y.2).J :=
  smallerBaseSmallEtaleEquivalence_functor_isContinuous B W S hW hS h Y φ

/-- The continuity of the inverse of
`AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalence`, at the spelling of the topologies as
projections of the small étale ringed sites. -/
instance smallerBaseSmallEtaleEquivalence_inverse_isContinuous_ringedSite :
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).inverse.IsContinuous
      (smallEtaleRingedSite B S hS Y.1 Y.2).J
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J :=
  smallerBaseSmallEtaleEquivalence_inverse_isContinuous B W S hW hS h Y φ

/-- `AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalence_functor_isContinuous` with the
categories spelled through the small étale ringed sites, as the tensor-product and
quasi-coherence API consumes it. -/
instance smallerBaseSmallEtaleEquivalence_functor_isContinuous_ringedSite' :
    @Functor.IsContinuous
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).C
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).category
      (smallEtaleRingedSite B S hS Y.1 Y.2).C (smallEtaleRingedSite B S hS Y.1 Y.2).category
      (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).functor
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J
      (smallEtaleRingedSite B S hS Y.1 Y.2).J :=
  smallerBaseSmallEtaleEquivalence_functor_isContinuous B W S hW hS h Y φ

/-- `AlgebraicGeometry.Space.smallerBaseSmallEtaleEquivalence_inverse_isContinuous` with the
categories spelled through the small étale ringed sites. -/
instance smallerBaseSmallEtaleEquivalence_inverse_isContinuous_ringedSite' :
    @Functor.IsContinuous
      (smallEtaleRingedSite B S hS Y.1 Y.2).C (smallEtaleRingedSite B S hS Y.1 Y.2).category
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).C
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).category
      (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).inverse
      (smallEtaleRingedSite B S hS Y.1 Y.2).J
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J :=
  smallerBaseSmallEtaleEquivalence_inverse_isContinuous B W S hW hS h Y φ

/-- The equivalence of small étale sites of `Y'` and `Y` is cocontinuous, its inverse being
continuous. -/
instance smallerBaseSmallEtaleEquivalence_functor_isCocontinuous :
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).functor.IsCocontinuous
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J
      (smallEtaleRingedSite B S hS Y.1 Y.2).J :=
  let adj := (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).toAdjunction
  (adj.isCocontinuous_iff_coverPreserving _ _).2 (CoverPreserving.of_isContinuous _ _ _)

/-- **The module equivalence of Stacks 04SG preserves quasi-coherence** (Stacks 03DM). -/
theorem isQuasicoherentOnSite_smallerBaseModules (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : M.IsQuasicoherentOnSite) :
    ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj
      M).IsQuasicoherentOnSite :=
  @DCAG.SheafOfModules.isQuasicoherentOnSite_reindex _ _ _ _ _ _
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ) _
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    (DCAG.SheafOfModules.isDenseSubsite_inverse_of_isContinuous
      (J := (smallEtaleRingedSite B S hS Y.1 Y.2).J)
      (J' := (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J) _) M hM

/-- **The module equivalence of Stacks 04SG preserves finite type.** -/
theorem isFiniteType_smallerBaseModules (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J M.val) :
    PresheafOfModules.IsFiniteType
      (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2).J
      ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj M).val :=
  DCAG.SheafOfModules.isFiniteType_reindex (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) M hM

/-- **The module equivalence of Stacks 04SG carries quasi-coherent modules of finite type to
coherent modules** when `Y'` is locally Noetherian (Stacks 07UB). -/
theorem isCoherent_smallerBaseModules
    [Fact (HasEtaleLocalProperty B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
      (fun V : Scheme.{u} => IsLocallyNoetherian V))]
    (M : Modules.{u, u} B S hS Y.1 Y.2) (hM : M.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J M.val) :
    IsCoherent B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
      (spaceOverSmallerBase B W S hW hS h Y φ).2
      ((smallerBaseModulesEquivalence.{u, u} B W S hW hS h Y φ).functor.obj M) :=
  (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B W hW _ _ _).2
    ⟨isQuasicoherentOnSite_smallerBaseModules B W S hW hS h Y φ M hM,
      isFiniteType_smallerBaseModules B W S hW hS h Y φ M hft⟩

end AlgebraicGeometry.Space

end
