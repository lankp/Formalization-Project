/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/WeaklyAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.Tags.StacksAttribute

/-!
# Weakly associated points: comparisons and inclusions

For a sheaf of modules on a scheme, the associated points are weakly associated, the weakly
associated points lie in the support, and the two notions agree at any point whose local ring
has a finitely generated maximal ideal — in particular everywhere on a locally Noetherian
scheme. Weakly associated points also behave well in a short exact sequence.

## Main results

* `AlgebraicGeometry.associatedPoints_subset_weaklyAssociatedPoints` and
  `AlgebraicGeometry.weaklyAssociatedPoints_subset_supp`: `Ass(F) ⊆ WeakAss(F) ⊆ Supp(F)`.
* `AlgebraicGeometry.weaklyAssociatedPoints_subset_of_shortExact` and
  `AlgebraicGeometry.weaklyAssociatedPoints_subset_union_of_shortExact`: the behaviour of weakly
  associated points in a short exact sequence.
* `AlgebraicGeometry.mem_associatedPoints_iff_mem_weaklyAssociatedPoints` and
  `AlgebraicGeometry.associatedPoints_eq_weaklyAssociatedPoints`: the two notions agree over a
  finitely generated maximal ideal, hence on a locally Noetherian scheme.

## Implementation notes

The source assumes quasi-coherence throughout, but only the subsheaf inclusion uses it: the
remaining arguments are statements about the stalks, where exactness of the stalk functor and
the corresponding module-theoretic results suffice. They are therefore stated for every sheaf
of modules.

A short exact sequence is a `CategoryTheory.ShortComplex` together with its `ShortExact`
property, and the induced short exact sequence of stalks is
  `DCAG.SheafOfModules.FlatShortExact.stalkShortExact`.

## References

* [Stacks Project, Tag 05AM](https://stacks.math.columbia.edu/tag/05AM)
* [Stacks Project, Tag 05AN](https://stacks.math.columbia.edu/tag/05AN)
* [Stacks Project, Tag 05AR](https://stacks.math.columbia.edu/tag/05AR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 05AM.** Every associated point of a sheaf of modules is weakly
associated. -/
@[stacks 05AM "associated points"]
lemma associatedPoints_subset_weaklyAssociatedPoints {X : Scheme.{u}} (F : X.Modules) :
    DCAG.Divisors.associatedPoints F ⊆ DCAG.Divisors.weaklyAssociatedPoints F :=
  DCAG.Divisors.associatedPoints_subset F

/-- **Stacks Project, Tag 05AN.** In a short exact sequence of quasi-coherent modules on a
scheme, the weakly associated points of the first module are weakly associated points of the
middle module. -/
@[stacks 05AN "subsheaf_inclusion"]
theorem weaklyAssociatedPoints_subset_of_shortExact {X : Scheme.{u}}
    (S : ShortComplex X.Modules) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
    [S.X₃.IsQuasicoherent] (hS : S.ShortExact) :
    DCAG.Divisors.weaklyAssociatedPoints S.X₁ ⊆ DCAG.Divisors.weaklyAssociatedPoints S.X₂ :=
  fun x hx => Module.weaklyAssociatedPrimes_subset_of_injective
    (f := OXModule.stalkLinearMap S.X₁ S.X₂ S.f x)
    (@OXModule.stalkMapAdd_injective_of_mono _ S.X₁ S.X₂ S.f hS.mono_f x) hx

/-- **Stacks Project, Tag 05AR.** At a point whose local-ring maximal ideal is finitely
generated, associated and weakly associated membership of a sheaf of modules coincide. -/
@[stacks 05AR "finite_generated_maximal_ideal"]
theorem mem_associatedPoints_iff_mem_weaklyAssociatedPoints {X : Scheme.{u}} (F : X.Modules)
    (x : X) (h : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).FG) :
    x ∈ DCAG.Divisors.associatedPoints F ↔
      x ∈ DCAG.Divisors.weaklyAssociatedPoints F := by
  change IsAssociatedPrimeStacks _ (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ↔
    IsWeaklyAssociatedPrime _ (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  unfold IsAssociatedPrimeStacks IsWeaklyAssociatedPrime
  simpa only [Submodule.colon_span, Submodule.bot_colon', eq_comm] using
    ((isAssociatedPrime_tfae_of_fg (R := X.presheaf.stalk x)
      (M := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) h).out 1 3)

/-- **Stacks Project, Tag 05AR.** On a locally Noetherian scheme, the associated points and
weakly associated points of a sheaf of modules coincide. -/
@[stacks 05AR "locally_noetherian"]
lemma associatedPoints_eq_weaklyAssociatedPoints (X : Scheme.{u}) [IsLocallyNoetherian X]
    (F : X.Modules) :
    DCAG.Divisors.associatedPoints F = DCAG.Divisors.weaklyAssociatedPoints F := by
  ext x
  exact mem_associatedPoints_iff_mem_weaklyAssociatedPoints F x
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).fg_of_isNoetherianRing

end AlgebraicGeometry
