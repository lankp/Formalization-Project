/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.Defs
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Localization and projective dimension

## Main results

* `Module.projectiveDimension_localizedModule_le`: if `M` has projective dimension at most `n` over
  `R`, then `S⁻¹M` has projective dimension at most `n` over `S⁻¹R`.

## References

* [Stacks Project, Tag 00O8](https://stacks.math.columbia.edu/tag/00O8)
-/

@[expose] public section

universe v u

open CategoryTheory

/-- **Stacks 00O8 (1).** Let `R` be a ring, `M` an `R`-module and `S ⊆ R` a multiplicative subset.
If `M` has projective dimension at most `n` over `R`, then `S⁻¹M` has projective dimension at most
`n` over `S⁻¹R`. -/
@[stacks 00O8 "(1)"]
theorem Module.projectiveDimension_localizedModule_le {R : Type u} [CommRing R] [Small.{v} R]
    (S : Submonoid R) (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ)
    (hM : Module.projectiveDimension R M ≤ n) :
    Module.projectiveDimension (Localization S) (LocalizedModule S M) ≤ n := by
  have : Small.{v} (Localization S) := small_of_surjective Localization.mkHom_surjective
  have : Small.{max u v} (Localization S) := small_of_surjective Localization.mkHom_surjective
  have : Small.{v} (LocalizedModule S M) :=
    small_of_surjective (IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M))
  calc Module.projectiveDimension (Localization S) (LocalizedModule S M)
      = CategoryTheory.projectiveDimension ((ModuleCat.of R M).localizedModule S) :=
        ModuleCat.projectiveDimension_eq_of_linearEquiv.{max u v, v}
          (M := ModuleCat.of (Localization S) (LocalizedModule S M))
          (N := (ModuleCat.of R M).localizedModule S)
          (Shrink.linearEquiv.{v} (Localization S) (LocalizedModule S M)).symm
    _ ≤ CategoryTheory.projectiveDimension (ModuleCat.of R M) :=
        ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule S _
    _ ≤ n := hM
