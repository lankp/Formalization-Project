/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiLocallyQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-separated algebraic spaces are Zariski locally quasi-separated over the base

Zariski local quasi-separatedness of an algebraic space asks for a Zariski covering by open
subspaces which are quasi-separated. An algebraic space quasi-separated over the base scheme
of the site admits the trivial such covering, by itself, so it is Zariski locally
quasi-separated over that base.

## References

* [Stacks Project, Tag 03DY](https://stacks.math.columbia.edu/tag/03DY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Quasi-separatedness over `S` transports along an isomorphism of presheaves. -/
theorem isQuasiSeparatedOver_of_iso
    {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ F')
    (hF : IsQuasiSeparatedOver B S hS F) : IsQuasiSeparatedOver B S hS F' := by
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk e (prod.mapIso e e) ?_)).1 hF
  simp [diag]

end AlgebraicGeometry.Space

end
