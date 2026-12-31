/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Effective Cartier divisors

## Main definitions

* `DCAG.Divisors.IsLocallyPrincipal`: a closed subscheme whose ideal is principal on an affine open
  around each point.
* `DCAG.Divisors.IsEffectiveCartierDivisor`: a closed subscheme whose ideal sheaf is invertible.

## References

* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Divisors

/-- A closed subscheme of `S` is *locally principal* when its sheaf of ideals is locally generated
by a single element: every point of `S` has an affine open neighbourhood on which the defining ideal
is principal. -/
@[stacks 01WR "locally_principal_closed_subscheme"]
abbrev IsLocallyPrincipal {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens), x ∈ (U : Set X) ∧ (I.ideal U).IsPrincipal

/-- An *effective Cartier divisor* on `S` is a closed subscheme `D ⊆ S` whose ideal sheaf `ℐ_D ⊆
𝒪_S` is an invertible `𝒪_S`-module. -/
@[stacks 01WR "effective_cartier_divisor", ega "II 8.9.4" "Setup hypothesis",
  stacks 02AR "effective cartier divisor"]
abbrev IsEffectiveCartierDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  DCAG.SheafOfModules.IsInvertible X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property
    (DCAG.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom)

/-- Every point of a scheme lies in an affine open, since the affine opens form a basis of the
topology. -/
theorem exists_affineOpens_mem {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ (U : Set X) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨V, hV⟩, hxV⟩

end DCAG.Divisors

end
