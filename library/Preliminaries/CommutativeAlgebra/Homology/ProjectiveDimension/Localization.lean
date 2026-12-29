/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.Defs
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Localization and bounds on projective and global dimension

Let `R` be a ring and `S ⊆ R` a multiplicative subset. Localization at `S` does not raise a
bound on the projective dimension of an `R`-module, nor on the global dimension of `R`.

## Main results

* `Module.projectiveDimension_localizedModule_le` (Stacks 00O8 (1)): if `M` has projective
  dimension `≤ n` over `R`, then `S⁻¹M` has projective dimension `≤ n` over `S⁻¹R`.

## Implementation notes

Projective dimension is `Module.projectiveDimension` (Stacks 00O4) and global dimension is
`ringGlobalDimension` (Stacks 00O6). Part (1) is Mathlib's
`ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule`, which localizes into
`Shrink (LocalizedModule S M)`; the linear equivalence with `LocalizedModule S M` itself carries
the bound across (`ModuleCat.projectiveDimension_eq_of_linearEquiv`). Part (2) follows from (1) as
in the source, every `S⁻¹R`-module being its own localization (`isLocalizedModule_id`).

## References

* [Stacks Project, Tag 00O8](https://stacks.math.columbia.edu/tag/00O8)
-/

@[expose] public section

universe v u

open CategoryTheory

/-- **Stacks 00O8 (1).** Let `R` be a ring, `M` an `R`-module and `S ⊆ R` a multiplicative
subset. If `M` has projective dimension `≤ n`, then `S⁻¹M` has projective dimension `≤ n` over
`S⁻¹R`. Projective dimension is the library's `Module.projectiveDimension` (Stacks 00O4); the
module `M` lives in any universe in which `R` is small, the hypothesis under which that invariant
is the source's minimal length of a projective resolution (00O5, 0CXC). The localization `S⁻¹M`
is `LocalizedModule S M` itself, in its own universe. -/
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

end
