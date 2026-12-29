/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/ExtremalDegrees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat

/-!
# Extremal cohomological degrees under an exact functor

Let `F : D(C) → D(D)` be an exact functor of derived categories and let `X` be a bounded object
of `D(C)`.  This file reads the extremal nonvanishing cohomological degrees of `F(X)` off those
of `X` and the behaviour of `F` on the single complexes of the cohomology modules of `X`.

Two halves, both proved by the canonical truncation triangles:

* **the bounds.** If `F` carries each `H^i(X)[0]` into `D^{≥ b - i}`, respectively
  `D^{≤ b - i}`, then `F(X)` lies in `D^{≥ b}`, respectively `D^{≤ b}`.  This is an induction
  on the width of the cohomological window of `X`, and for the `≤` half it is the argument of
  `DCAG.PowerTorsionVanishing`, which has it as a private lemma for a bounded object; both
  halves are given here, publicly and with the two bounds of `X` as explicit arguments.

* **the nonvanishing**, which the bounds alone never give.  At the bottom: if `X` has no
  cohomology below `a` and `F(τ^{≥ a+1}X)` has none below `n + 1`, then
  `H^n(F(H^a(X)[-a])) ⟶ H^n(F(X))` is injective, because the connecting map into it comes from
  `H^{n-1}(F(τ^{≥ a+1}X)) = 0`.  Dually at the top with a surjection.  So nonvanishing of the
  cohomology of `F` at the extremal single complex of `X` propagates to `F(X)` itself.

## The extremal-degree Künneth step of [stacks 0E2D]

`StacksFrontier.RingTheory.Dualizing.RelativeUniquenessDuality` needs this for `F = X ⊗ᴸ_A -` and
`T` an object of `D(A)` whose cohomology is killed by the maximal ideal.  The hypotheses of
`extremalDegrees` are then exactly the statement that `X ⊗ᴸ_A N[0]` has the same cohomological
window and the same extremal nonvanishing as `X ⊗ᴸ_A κ` for every `A`-module `N ≠ 0` killed by
the maximal ideal, **and that is now a theorem too**: it is the dévissage of a `κ`-vector space,
`DCAG.ResidueDevissage.of_residueField` of
`StacksFrontier.Homology.Tor.ResidueDevissage`, which also assembles the two into
`DCAG.ResidueDevissage.extremalDegrees_of_isTorsionBySet` — this theorem with all four of
its hypotheses discharged from the behaviour of `F` at the residue field alone.  Nothing of that
step is carried any longer.

## Implementation notes

The truncation comparison isomorphisms `τ^{<c}X ⟶ X` in degrees `< c` and `X ⟶ τ^{≥c}X` in
degrees `≥ c` are reproved here rather than imported: `DCAG.PowerTorsionVanishing` has
them as private lemmas.  They are read off the long exact sequence of the triangle
`τ^{<c}X ⟶ X ⟶ τ^{≥c}X` through
`CategoryTheory.DerivedCategory.HomologySequence`, which is also what the nonvanishing half uses.

The shift bookkeeping is confined to `DCAG.ExtremalDegrees.mapSingleShiftIso`: the single
complex in degree `a` is the shift by `-a` of the single complex in degree `0`, by the shift
isomorphism of the single functors, and `F` commutes with shifts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ExtremalDegrees

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type w} [Category.{w'} D] [Abelian D]

/-! ### The single complex in degree `a` as a shift -/

/-- `F` applied to the single complex of `N` in degree `a` is the shift by `-a` of `F` applied to
the single complex of `N` in degree zero. -/
def mapSingleShiftIso (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] (N : C)
    (a : ℤ) :
    F.obj ((singleFunctor C a).obj N) ≅ (F.obj ((singleFunctor C 0).obj N))⟦-a⟧ :=
  F.mapIso (((singleFunctors C).shiftIso (-a) a 0 (by omega)).app N).symm ≪≫
    (F.commShiftIso (-a)).app ((singleFunctor C 0).obj N)

end DCAG.ExtremalDegrees

end
