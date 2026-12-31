/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RankDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank

/-!
# The rank of a finite locally free sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.finiteLocallyFreeRank`: the rank of a finite locally free sheaf of modules,
  as a locally constant function with values in `ℕ`.

## Main results

* `DCAG.SheafOfModules.finiteLocallyFreeRank_eq_card`: if the module is free on the basis `I` over
  an open set, then its rank at the points of this set is the number of elements of `I`.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u v w

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  (F : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O))
  (hO : LocallyFreeRank.StalksNontrivial X O)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F]

/-- The rank of a finite locally free sheaf of modules, as a locally constant function with values
in `ℕ`.  The stalks of the structure sheaf are assumed nonzero. -/
@[sga "6 I 6.0"]
noncomputable def finiteLocallyFreeRank : LocallyConstant X ℕ :=
  (LocallyFreeRank.locallyFreeRank F hO).map Cardinal.toNat

/-- If the module is free on the basis `I` over an open set, then its rank at the points of this set
is the number of elements of `I`. -/
theorem finiteLocallyFreeRank_eq_card
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData)
    (i : q.I) (x : X) (hx : x ∈ q.X i) :
    finiteLocallyFreeRank F hO x = Nat.card (q.generators i).I := by
  have h := LocallyFreeRank.locallyFreeRank_eq_mk_generators F hO q hq i x hx
  change Cardinal.toNat (LocallyFreeRank.locallyFreeRank F hO x) = _
  rw [h, Nat.card]

end RingedSpace

end DCAG.SheafOfModules

end
