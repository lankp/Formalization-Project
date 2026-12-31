/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/HProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.Basic

/-!
# H-quasi-projective morphisms as open immersions

## Main results

* `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isHProjective_of_isHQuasiProjective`:
  an H-quasi-projective morphism is an open immersion followed by an H-projective morphism.
* `DCAG.QuasiProjectiveCompactification.isHQuasiProjective_of_exists_isOpenImmersion_isHProjective`:
  the converse for quasi-compact morphisms.

## References

* [Stacks Project, Tag 07RM](https://stacks.math.columbia.edu/tag/07RM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.QuasiProjectiveCompactification

/-! ### Projective compactifications -/

/-- An H-quasi-projective morphism is an open immersion followed by an H-projective morphism
(compare Stacks 07RM). -/
theorem exists_isOpenImmersion_isHProjective_of_isHQuasiProjective {X S : Scheme.{u}}
    {f : X ⟶ S} (hf : IsHQuasiProjective f) :
    ∃ (X' : Scheme.{u}) (i : X ⟶ X') (p : X' ⟶ S),
      IsOpenImmersion i ∧ IsProjectiveMorphism p ∧ i ≫ p = f := by
  obtain ⟨n, i, hi, hic, hif⟩ := hf
  obtain ⟨X', j, c, hj, hc, hjc⟩ := exists_isOpenImmersion_isClosedImmersion i hi hic
  refine ⟨X', j, c ≫ (projectiveSpaceOver n S ↘ S), hj,
    (isProjectiveMorphism_projectiveSpaceOver n S).comp_isClosedImmersion c, ?_⟩
  rw [← Category.assoc, hjc, hif]

/-- A quasi-compact morphism that is an open immersion followed by an H-projective morphism is
H-quasi-projective. -/
theorem isHQuasiProjective_of_exists_isOpenImmersion_isHProjective {X S : Scheme.{u}}
    {f : X ⟶ S} (hf : QuasiCompact f)
    (h : ∃ (X' : Scheme.{u}) (i : X ⟶ X') (p : X' ⟶ S),
      IsOpenImmersion i ∧ IsProjectiveMorphism p ∧ i ≫ p = f) :
    IsHQuasiProjective f := by
  obtain ⟨X', i, p, hi, hp, rfl⟩ := h
  have := hi
  exact hp.isHQuasiProjective_comp i hf

end DCAG.QuasiProjectiveCompactification

end
