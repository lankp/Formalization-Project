/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/AffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjectiveOfHQuasiProjective
public import SchemeTheory.MorphismsOfSchemes.LocallyProjectiveHProjective.Sym

/-!
# Projective morphisms to an affine scheme

## Main results

* `AlgebraicGeometry.isProjective_iff_isProjectiveMorphism_of_isAffine`: a morphism `X ⟶ S` to an
  affine scheme is projective if and only if `X` has a closed immersion over `S` into some `ℙⁿ_S`.

## References

* [Stacks Project, Tag 01W9](https://stacks.math.columbia.edu/tag/01W9)
* [Stacks Project, Tag 01WB](https://stacks.math.columbia.edu/tag/01WB)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For a projective morphism `X ⟶ S` to an affine scheme there is a closed immersion over `S` of
`X` into some `ℙⁿ_S`. -/
theorem isProjectiveMorphism_of_isProjective_of_isAffine [IsAffine S] (hf : IsProjective f) :
    IsProjectiveMorphism f :=
  (DCAG.LocallyProjectiveHProjective.isProjectiveMorphism_morphismRestrict_of_isProjective hf
    (isAffineOpen_top S)).of_iso X.topIso S.topIso
    (morphismRestrict_ι f ⊤).symm

/-- A morphism `X ⟶ S` to an affine scheme is projective if and only if there is a closed immersion
over `S` of `X` into some `ℙⁿ_S` ([Stacks, Tag 01WB]). -/
theorem isProjective_iff_isProjectiveMorphism_of_isAffine [IsAffine S] :
    IsProjective f ↔ IsProjectiveMorphism f :=
  ⟨isProjectiveMorphism_of_isProjective_of_isAffine f,
    fun hf ↦ hf.isProjective⟩

end AlgebraicGeometry
