/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/Trivialize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic

/-!
# A section trivializes an invertible module on its nonvanishing locus

A global section `s` of an invertible module `M` on a scheme is a basis of `M` on its nonvanishing
locus `X_s` ([Stacks, Tag 01CY]).

## Main results

* `DCAG.NonvanishingSpelling.bijective_smul`: the map `a ↦ a • s` from `Γ(X, W)` to `Γ(M, W)` is
  bijective for `W ⊆ X_s`.
* `DCAG.NonvanishingSpelling.isIso_over_nonvanishingOpen`: the morphism `𝒪_X ⟶ M` of `s` is an
  isomorphism over `X_s`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification
open DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingSpelling

variable (X : Scheme.{u}) (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M]

/-! ### Multiplication by a nonvanishing section -/

/-- Multiplication by a global section `s` of an invertible module `M` is a bijection from `Γ(X, W)`
to `Γ(M, W)` for every open `W` in the nonvanishing locus of `s` ([Stacks, Tag 01CY]). -/
theorem bijective_smul (s : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M s) :
    Function.Bijective
      fun a : Γ(X, W) ↦ a • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s :=
  DCAG.NonvanishingTrivialize.bijective_smul (X := X.toRingedSpace)
    (L := toSheafOfModules X M) ((sectionsEquiv X M).symm s)
    (hW.trans_eq (nonvanishingOpen_symm_eq X M s).symm)

/-- Every section of an invertible module `M` over an open in the nonvanishing locus of `s` is `a •
s` for a unique function `a`. -/
theorem existsUnique_smul_eq (s : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M s) (t : Γ(M, W)) :
    ∃! a : Γ(X, W), a • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = t :=
  (bijective_smul X M s hW).existsUnique t

/-! ### The morphism from the structure sheaf -/

omit [DCAG.Ample.IsInvertibleModule X M] in
/-- The morphism `𝒪_X ⟶ M` of a global section `s` is multiplication by `s` on sections. -/
theorem unitHom_app (s : Γ(M, ⊤)) (W : X.Opens) (a : Γ(X, W)) :
    ((toSheafOfModules X M).unitHomEquiv.symm ((sectionsEquiv X M).symm s)).val.app (op W) a
      = a • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s :=
  DCAG.NonvanishingTrivialize.unitHomEquiv_symm_app ((sectionsEquiv X M).symm s) W a

/-- The morphism `𝒪_X ⟶ M` of a global section `s` of an invertible module is an isomorphism over
every open in the nonvanishing locus of `s`. -/
theorem isIso_over_of_le (s : Γ(M, ⊤)) {U : X.Opens}
    (hU : U ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M s) :
    IsIso (((toSheafOfModules X M).unitHomEquiv.symm ((sectionsEquiv X M).symm s)).over U) :=
  DCAG.NonvanishingTrivialize.isIso_over_of_le (X := X.toRingedSpace)
    (L := toSheafOfModules X M) ((sectionsEquiv X M).symm s)
    (hU.trans_eq (nonvanishingOpen_symm_eq X M s).symm)

/-- The morphism `𝒪_X ⟶ M` of a global section `s` of an invertible module is an isomorphism over
the nonvanishing locus of `s` ([Stacks, Tag 01CY]). -/
instance isIso_over_nonvanishingOpen (s : Γ(M, ⊤)) :
    IsIso (((toSheafOfModules X M).unitHomEquiv.symm ((sectionsEquiv X M).symm s)).over
      (DCAG.NonvanishingOpen.nonvanishingOpen X M s)) :=
  isIso_over_of_le X M s le_rfl

end DCAG.NonvanishingSpelling
