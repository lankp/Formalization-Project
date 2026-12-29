/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/ContractingRationalCurves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing

/-!
# The first direct image of the structure sheaf and the first cohomology of a fibre

Let `f : X ⟶ Y` be proper and let `y ∈ Y` be a point whose fibre has dimension at most one.
[Stacks, Tag 0E7F] deduces `H¹(X_y, 𝒪_{X_y}) = 0` from the vanishing of `R¹ f_* 𝒪_X`, or more
generally from the vanishing of `R¹ f'_* 𝒪_{X'}` for a base change `g : Y' ⟶ Y` whose image
contains `y`; [Stacks, Tag 0E7G] goes back, producing from `H¹(X_y, 𝒪_{X_y}) = 0` an open
neighbourhood of `y` over which `R¹ f_* 𝒪_X` vanishes universally. Both proofs quote the same two
clauses about `R¹ f_* 𝒪_X`: that it is quasi-coherent **of finite type** ([Stacks, Tag 0EX4]) and
that **its formation commutes with arbitrary base change** ([Stacks, Tag 0E7D], through
[Stacks, Tag 0EX3] (b)).

Both clauses are proved in this development for fibre dimension one: the finite-type clause is
`firstDirectImageFiniteTypeOfFibreDimensionOne` (`FirstDirectImageFiniteType.lean`), and the
base-change clause, in the vanishing form the two arguments use, is
`isZero_pullback_firstDirectImage_iff_of_isPullback` (`FirstDirectImageBaseChangeVanishing.lean`).
Those files import this one, so the argument below takes the two clauses as arguments `hft` and
`hbc`; [Stacks, Tag 0E7G] itself, with no further argument, is
`exists_isOpen_isZero_restrict_firstDirectImage_of_isPullback_of_isZero_cohomologyOne_fiber` and
`exists_isOpen_firstDirectImage_vanishes_universally` in `VanishingNeighbourhood.lean`.
The connecting device is the support of a module of finite type: it is closed
(`SheafOfModules.isClosed_supp`) and its formation commutes with pullback
(`SheafOfModules.supp_pullback`), which is exactly what replaces the source's passage through the
finite module `M` over an affine base, Nakayama's lemma and the localisation `M_f = 0`.

## Main results

All in the namespace `DCAG.AlgebraicGeometry.TopDegreeBaseChange`.

[Stacks, Tag 0E7F] itself is
`isZero_firstCohomologyStructureSheaf_fiber_of_isZero_firstDirectImage` and its `_baseChange`
form in `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/FibreFirstCohomology.lean`, without
the hypotheses `hft` and `hbc`.

Along the way, three facts about supports that the two arguments share:
`notMem_supp_iff_isZero_stalk`, `notMem_supp_of_isZero_pullback`,
`isZero_pullback_fromSpecResidueField_of_notMem_supp`, and the neighbourhood statement
`exists_isOpen_isZero_restrict_of_isZero_stalk`.

Also `isZero_firstDirectImage_structureSheaf_restrict`: the vanishing of `R¹ f_* 𝒪_X` passes to
the restriction of `f` over an open of the base.

## Implementation notes

`AlgebraicGeometry.Scheme.Hom.fiber` is *defined* as `pullback f (Y.fromSpecResidueField y)` and
`AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField` as the second projection of that pullback,
so instantiating `hbc` at `g := Y.fromSpecResidueField y` already speaks about the fibre; the
normalised forms are named in explicit `have`s so that no step depends on unfolding a `def`.

Properness of `f.fiberToSpecResidueField y` is not found by instance search, because that `def`
is not unfolded by it. It is obtained from `CategoryTheory.MorphismProperty.of_isPullback`
applied to `CategoryTheory.IsPullback.of_hasPullback`, after which quasi-separatedness follows by
instance search; quasi-compactness is already an instance.

`SheafOfModules.IsFiniteType` is passed as an explicit argument rather than an instance binder:
at the `AlgebraicGeometry.Scheme.Modules` spelling instance search does not match Mathlib's
instances, the same wall `TopDegreeBaseChange/FinitePresentationSuffices.lean` documents.

The fibre dimension bound is carried because the tags state it, but it is not used: the two
arguments use it only to make the two quoted clauses available, and here those clauses are
arguments.

## References

* [Stacks Project, Tag 0E7F](https://stacks.math.columbia.edu/tag/0E7F)
* [Stacks Project, Tag 0E7G](https://stacks.math.columbia.edu/tag/0E7G)
* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

variable {X Y : Scheme.{u}}

/-- A point misses the support of a sheaf of modules exactly when the stalk there is a zero
object. -/
theorem notMem_supp_iff_isZero_stalk {Z : Scheme.{u}} (M : Z.Modules) (z : Z) :
    z ∉ SheafOfModules.supp M ↔ IsZero (M.presheaf.stalk z) := by
  refine ⟨fun h => AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩, fun h hz => ?_⟩
  · have ha : ∀ a : M.presheaf.stalk z, a = 0 := fun a => by
      by_contra hA
      exact h ⟨a, hA⟩
    rw [ha a, ha b]
  · have _ : Subsingleton (M.presheaf.stalk z) := AddCommGrpCat.isZero_iff_subsingleton.mp h
    obtain ⟨a, ha⟩ := hz
    exact ha (Subsingleton.elim (α := M.presheaf.stalk z) a 0)

/-- **A module of finite type with a vanishing stalk vanishes on a neighbourhood.** The support
of a sheaf of modules of finite type is closed (`SheafOfModules.isClosed_supp`), so its
complement is an open neighbourhood of any point whose stalk vanishes, and the restriction of the
module to that open has all its stalks zero.

This is the geometric form of the source's final step, where a finite module with vanishing
localisation at `𝔭` is killed by some `a ∉ 𝔭` and hence vanishes on `D(a)`. -/
theorem exists_isOpen_isZero_restrict_of_isZero_stalk {Z : Scheme.{u}} (M : Z.Modules)
    (hM : M.IsFiniteType) (z : Z) (h : IsZero (M.presheaf.stalk z)) :
    ∃ V : Z.Opens, z ∈ V ∧ IsZero ((Scheme.Modules.restrictFunctor V.ι).obj M) := by
  have _ : M.IsFiniteType := hM
  refine ⟨⟨(SheafOfModules.supp M)ᶜ, (SheafOfModules.isClosed_supp M).isOpen_compl⟩,
    (notMem_supp_iff_isZero_stalk M z).mpr h, ?_⟩
  refine isZero_of_forall_isZero_stalk _ fun w => ?_
  exact IsZero.of_iso ((notMem_supp_iff_isZero_stalk M _).mp w.2)
    ((Scheme.Modules.restrictStalkNatIso _ w).app M)

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
