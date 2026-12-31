/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiLocallyQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated

/-!
# Quasi-separated algebraic spaces under isomorphisms

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparatedOver_of_iso`: an algebraic space isomorphic to a
  quasi-separated one is quasi-separated.

## References

* [Stacks Project, Tag 03DY](https://stacks.math.columbia.edu/tag/03DY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space isomorphic to a quasi-separated one is quasi-separated. -/
theorem isQuasiSeparatedOver_of_iso
    {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ F')
    (hF : IsQuasiSeparatedOver B S hS F) : IsQuasiSeparatedOver B S hS F' := by
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk e (prod.mapIso e e) ?_)).1 hF
  simp [diag]

end AlgebraicGeometry.Space

end
