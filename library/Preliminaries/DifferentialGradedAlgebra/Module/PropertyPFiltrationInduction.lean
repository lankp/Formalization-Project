/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPFiltrationInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; general universes; direct sums over
the natural numbers; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.Bijective
public import Preliminaries.DifferentialGradedAlgebra.Module.Telescope

/-!
# Induction along a filtration as in property (P)

A property of differential graded modules that holds for the direct sums of shifts of `A` and is
stable under isomorphisms, countable direct sums, and extensions and cokernels in admissible short
exact sequences holds for all modules with property (P).

## Main results

* `DifferentialGradedModule.PropertyPFiltration.induction`: this induction principle

## References

* [Stacks Project, Tag 09KK](https://stacks.math.columbia.edu/tag/09KK)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- The direct sum over `ℕ` is a direct sum over a type of the universe `w`. -/
private noncomputable def directSumObjULiftIso (N : ℕ → DifferentialGradedModule.{u, v, w} A) :
    directSumObj (fun i : ULift.{w} ℕ ↦ N i.down) ≅ directSumObj N :=
  (isColimitDirectSumObj fun i : ULift.{w} ℕ ↦ N i.down).coconePointsIsoOfNatIso
    ((isColimitDirectSumObj N).whiskerEquivalence (Discrete.equivalence Equiv.ulift))
    (Discrete.natIso fun _ ↦ Iso.refl _)

/-- Let `p` be a property of differential graded modules that is stable under isomorphisms and
countable direct sums, holds for the direct sums of shifts of `A`, and holds for `L` (for `M`) in an
admissible short exact sequence `0 → K → L → M → 0` if it holds for `K` and `M` (for `K` and `L`).
Then `p` holds for every module with a filtration as in property (P). -/
theorem PropertyPFiltration.induction (p : DifferentialGradedModule.{u, v, max v w} A → Prop)
    (hiso : ∀ {M M' : DifferentialGradedModule.{u, v, max v w} A}, (M ≅ M') → p M → p M')
    (hshifts : ∀ (ι : Type (max v w)) (k : ι → ℤ), p (directSumShifts A k))
    (hsums : ∀ (ι : Type (max v w)) [Countable ι]
      (N : ι → DifferentialGradedModule.{u, v, max v w} A), (∀ i, p (N i)) → p (directSumObj N))
    (hext : ∀ {K L M : DifferentialGradedModule.{u, v, max v w} A} (i : K ⟶ L) (q : L ⟶ M),
      IsAdmissibleShortExact i q → p K → p M → p L)
    (hcoker : ∀ {K L M : DifferentialGradedModule.{u, v, max v w} A} (i : K ⟶ L) (q : L ⟶ M),
      IsAdmissibleShortExact i q → p K → p L → p M)
    {P : DifferentialGradedModule.{u, v, max v w} A} (F : PropertyPFiltration P) : p P := by
  have hF (i : ℕ) : p (F.F i) := by
    induction i with
    | zero => exact hiso (Hom.isoOfBijective F.bottomMap F.bottom_bijective).symm (hshifts _ _)
    | succ i ih => exact hext _ _ (F.isAdmissibleShortExact_incl_quotientMap i) ih (hshifts _ _)
  have hsum := hiso (directSumObjULiftIso F.F) (hsums _ _ fun i ↦ hF i.down)
  exact hcoker _ _ F.isAdmissibleShortExact_telescopeMap hsum hsum

end DifferentialGradedModule
