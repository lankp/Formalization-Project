/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/WeaklyAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated

/-!
# Weakly associated points

## Main results

* `AlgebraicGeometry.associatedPoints_subset_weaklyAssociatedPoints`: `Ass(F) ⊆ WeakAss(F)`.
* `AlgebraicGeometry.associatedPoints_eq_weaklyAssociatedPoints`: `Ass(F) = WeakAss(F)` on a
  locally Noetherian scheme.

## References

* [Stacks Project, Tag 05AM](https://stacks.math.columbia.edu/tag/05AM)
* [Stacks Project, Tag 05AN](https://stacks.math.columbia.edu/tag/05AN)
* [Stacks Project, Tag 05AR](https://stacks.math.columbia.edu/tag/05AR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Every associated point of a sheaf of modules is weakly associated. -/
@[stacks 05AM "associated points"]
lemma associatedPoints_subset_weaklyAssociatedPoints {X : Scheme.{u}} (F : X.Modules) :
    DCAG.Divisors.associatedPoints F ⊆ DCAG.Divisors.weaklyAssociatedPoints F :=
  DCAG.Divisors.associatedPoints_subset F

/-- In a short exact sequence of quasi-coherent modules on a scheme, the weakly associated points of
the first module are weakly associated points of the middle module. -/
@[stacks 05AN "subsheaf_inclusion"]
theorem weaklyAssociatedPoints_subset_of_shortExact {X : Scheme.{u}}
    (S : ShortComplex X.Modules) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
    [S.X₃.IsQuasicoherent] (hS : S.ShortExact) :
    DCAG.Divisors.weaklyAssociatedPoints S.X₁ ⊆ DCAG.Divisors.weaklyAssociatedPoints S.X₂ := by
  intro x hx
  let g : TopCat.Presheaf.stalk (C := Ab.{u}) S.X₁.val.presheaf x →ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) S.X₂.val.presheaf x :=
    DCAG.Modules.stalkLinearMap (O := X.presheaf) S.f.val
  exact Module.weaklyAssociatedPrimes_subset_of_injective (f := g)
    ((SheafOfModules.mono_iff_injective_stalkMap S.f).1 hS.mono_f x) hx

/-- At a point whose local-ring maximal ideal is finitely generated, associated and weakly
associated membership of a sheaf of modules coincide. -/
@[stacks 05AR "finite_generated_maximal_ideal"]
theorem mem_associatedPoints_iff_mem_weaklyAssociatedPoints {X : Scheme.{u}} (F : X.Modules)
    (x : X) (h : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).FG) :
    x ∈ DCAG.Divisors.associatedPoints F ↔
      x ∈ DCAG.Divisors.weaklyAssociatedPoints F := by
  change IsStrictlyAssociatedPrime _ (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ↔
    IsWeaklyAssociatedPrime _ (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  unfold IsStrictlyAssociatedPrime IsWeaklyAssociatedPrime
  simpa only [Submodule.colon_span, Submodule.bot_colon', eq_comm] using
    ((isAssociatedPrime_tfae_of_fg (R := X.presheaf.stalk x)
      (M := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) h).out 1 3)

/-- On a locally Noetherian scheme, the associated points and weakly associated points of a sheaf of
modules coincide. -/
@[stacks 05AR "locally_noetherian"]
lemma associatedPoints_eq_weaklyAssociatedPoints (X : Scheme.{u}) [IsLocallyNoetherian X]
    (F : X.Modules) :
    DCAG.Divisors.associatedPoints F = DCAG.Divisors.weaklyAssociatedPoints F := by
  ext x
  exact mem_associatedPoints_iff_mem_weaklyAssociatedPoints F x
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).fg_of_isNoetherianRing

end AlgebraicGeometry
