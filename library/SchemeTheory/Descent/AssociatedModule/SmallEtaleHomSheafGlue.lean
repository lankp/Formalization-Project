/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleHomSheafGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# The structure presheaf of the small étale site with values in commutative rings

## Main definitions

* `AlgebraicGeometry.SmallEtale.commStructurePresheaf`: the presheaf of commutative rings
  `U ↦ Γ(U, 𝒪_U)` on the small étale site of a scheme.

## References

* [Stacks Project, Tag 04TT](https://stacks.math.columbia.edu/tag/04TT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The internal hom on the small étale site -/

/-- The presheaf of commutative rings `U ↦ Γ(U, 𝒪_U)` on the small étale site of `S`. It is an
abbreviation, so that its values are found to be commutative rings. -/
noncomputable abbrev commStructurePresheaf : (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  ((inclusion B S hS ⋙ Over.post B.inclusion) ⋙ Over.forget S).op ⋙ Scheme.Γ

end AlgebraicGeometry.SmallEtale

end
