/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/OpcyclesFiniteFreeSummand.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.FlatFinitePresentation

/-!
# Flat modules of finite presentation are locally direct summands of finite free modules

## Main definitions

* `DCAG.Cohomology.OpcyclesFiniteFreeSummand.equivRestrictFreeIso`: the free module of rank `n` over
  an open `V` corresponds to `O^{⊕ n}` on the open subspace `X|_V`.

## Main results

* `DCAG.Cohomology.OpcyclesFiniteFreeSummand.exists_isDirectSummandOfFiniteFree_restrict_of_isFlat`:
  a flat module of finite presentation is locally a direct summand of a finite free module on an
  open subspace.

## References

* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
* [Stacks Project, Tag 08C5](https://stacks.math.columbia.edu/tag/08C5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open StrictlyPerfect AlgebraicGeometry.RingedSpace

namespace DCAG.Cohomology.OpcyclesFiniteFreeSummand

universe u

variable {X : RingedSpace.{u, u}}

/-- The equivalence of modules over `V` with modules on the open subspace `X|_V` sends the free
module of rank `n` to `O^{⊕ n}`. -/
def equivRestrictFreeIso (X : RingedSpace.{u, u}) (V : Opens X.carrier) (n : ℕ) :
    (sheafOfModulesEquivRestrict.{u} X V).functor.obj
        (SheafOfModules.free (R := (structureSheafOfRings X).over V) (ULift.{u} (Fin n))) ≅
      finiteFree (X.restrict V.isOpenEmbedding) n :=
  (sheafOfModulesEquivRestrict.{u} X V).functor.mapIso
      (DCAG.SheafOfModules.SliceFinite.freeOverIso (Rs := structureSheafOfRings X) V
        (ULift.{u} (Fin n))) ≪≫
    (restrictModules.{u, u, u} X V).mapIso
      (AlgebraicGeometry.RingedSpace.finiteFreeIsoFree X n).symm ≪≫
    restrictModulesFiniteFreeIso X V n

/-- Every point has a neighbourhood `V` such that a given flat module of finite presentation is a
direct summand of a finite free module on the open subspace `X|_V`. See [Stacks, Tag 08BL]. -/
theorem exists_isDirectSummandOfFiniteFree_restrict_of_isFlat
    (M : OXMod.{u, u} X) [hfp : M.IsFinitePresentation]
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M)
    (x : X.carrier) :
    ∃ V : Opens X.carrier, x ∈ V ∧
      IsDirectSummandOfFiniteFree ((restrictModules.{u, u, u} X V).obj M) := by
  obtain ⟨V, hxV, n, ⟨ρ⟩⟩ :=
    DCAG.SheafOfModules.isLocallyFiniteFreeSummand_of_isFlat_of_isFinitePresentation M
      (hfp₀ := hfp) hM x
  refine ⟨V, hxV, (isDirectSummandOfFiniteFree_iff_retract _).2 ⟨n, ⟨?_⟩⟩⟩
  exact (ρ.map (sheafOfModulesEquivRestrict.{u} X V).functor).trans
    (equivRestrictFreeIso X V n).retract

end DCAG.Cohomology.OpcyclesFiniteFreeSummand

end
