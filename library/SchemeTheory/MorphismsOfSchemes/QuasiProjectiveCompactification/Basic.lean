/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic

/-!
# Quasi-compact immersions

## Main results

* `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isClosedImmersion`: a quasi-compact
  immersion is an open immersion followed by a closed immersion.
* `DCAG.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated`: if `g ≫ q` is
  quasi-compact and `q` is separated, then `g` is quasi-compact.

## References

* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
* [Stacks Project, Tag 03GI](https://stacks.math.columbia.edu/tag/03GI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.QuasiProjectiveCompactification

/-! ### Factorization of a quasi-compact immersion -/

/-- **Stacks 01RG.** A quasi-compact immersion is an open immersion followed by a closed immersion.
This is `AlgebraicGeometry.IsImmersion.isImmersion_iff_exists_of_quasiCompact` with explicit
hypotheses. -/
theorem exists_isOpenImmersion_isClosedImmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : IsImmersion g) (hgc : QuasiCompact g) :
    ∃ (X' : Scheme.{u}) (j : X ⟶ X') (c : X' ⟶ Y),
      IsOpenImmersion j ∧ IsClosedImmersion c ∧ j ≫ c = g := by
  have := hg
  have := hgc
  exact (IsImmersion.isImmersion_iff_exists_of_quasiCompact (f := g)).mp hg

/-! ### Quasi-compactness -/

/-- If `g ≫ q` is quasi-compact and `q` is separated, then `g` is quasi-compact (compare Stacks
03GI). -/
theorem quasiCompact_of_comp_isSeparated {X Y S : Scheme.{u}} (g : X ⟶ Y) (q : Y ⟶ S)
    (hq : IsSeparated q) (hgq : QuasiCompact (g ≫ q)) : QuasiCompact g := by
  have := hq
  have := hgq
  exact QuasiCompact.of_comp g q

end DCAG.QuasiProjectiveCompactification

end
