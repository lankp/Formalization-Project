/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.StrictTransform
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation

/-!
# The strict transform over the blowup

Let `f : X ⟶ S` be a morphism of schemes, `ℐ` an ideal sheaf on `S` and `ℱ` a module on `X`. The
strict transform `X'` of `X` is a scheme over the blowup of `S` in `ℐ`, and it carries the strict
transform of `ℱ`.

## Main definitions

* `DCAG.Blowup.strictTransformMap`: the morphism from the strict transform of `X` to the blowup.
* `DCAG.Blowup.strictTransformModule`: the strict transform of a module, on the strict transform of
  `X`.

## Main results

* `DCAG.Blowup.IsAdmissibleBlowup.isProper`: an admissible blowup is proper.

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- The morphism from the strict transform of `X` to the blowup of `S`. -/
def strictTransformMap : strictTransform f ℐ ⟶ blowUp ℐ :=
  strictTransformι f ℐ ≫ blowUpPullbackToBlowUp f ℐ

/-- The strict transform of a module on `X`, as a module on the strict transform of `X`. -/
def strictTransformModule (ℱ : X.Modules) : (strictTransform f ℐ).Modules :=
  (Scheme.Modules.pullback (strictTransformι f ℐ)).obj (strictTransformSheaf f ℐ ℱ)

/-- A `U`-admissible blowup is proper. -/
theorem IsAdmissibleBlowup.isProper {X X' : Scheme.{u}} {U : X.Opens} {g : X' ⟶ X}
    (h : IsAdmissibleBlowup U g) : IsProper g := by
  obtain ⟨I, hfp, -, e, he⟩ := h
  exact IsAdmissibleBlowup.isProper_of_fg e he
    ((DCAG.Flatness.finitePresentation_subschemeι_iff I).mp hfp)

end DCAG.Blowup

end
