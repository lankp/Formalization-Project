/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/DegreeNegation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification

/-!
# Negating the grading of a sheaf of graded algebras

A sheaf of graded algebras `A` (`SheafOfModules.GradedAlgebra`) is graded by `ℤ`, and the
differential of a sheaf of differential graded algebras
(`SheafOfModules.DifferentialGradedAlgebra`) *raises* that grading by one, because its underlying
complex is a `CochainComplex`. The Koszul differential lowers the exterior grading by one, so an
exterior algebra carrying it has to be read with the grading negated before it can be a sheaf of
differential graded algebras. This file performs that reindexing:
`SheafOfModules.GradedAlgebra.negate A` has `A.piece (-n)` in degree `n`.

The reindexing is not a relabelling of a family alone: the multiplication of `A` in degrees `-i`
and `-j` lands in `A.piece (-i + -j)`, whereas degree `i + j` of the reindexed algebra is
`A.piece (-(i + j))`. Those two integers are equal but not definitionally so, so the
multiplication has to be transported along the equality, which is what
`SheafOfModules.BilinearMap.castCodomain` does.

## Main results

* `SheafOfModules.gradedCast_apply_const`, `gradedCast_zsmul`,
  `gradedCast_comp`, `SheafOfModules.heq_gradedCast`, `restriction_gradedCast`,
  `restriction_zsmul_gradedCast` and `restriction_gradedCast_add_zsmul`: the elementary calculus
  of `SheafOfModules.gradedCast`. Each is proved by substituting the degree equality, and
  together they are what lets a law stated with `gradedCast` be reduced to one with none.
  Additivity and the composite of two transports are the general
  `SheafOfModules.gradedCast_add` and `SheafOfModules.gradedCast_trans` of
  `Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits`, stated
  for an arbitrary
  family of types rather than for a family of sheaves of modules; commutation with a degreewise
  family of maps is `SheafOfModules.gradedCast_dependent` of
  `Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRelativeTensorUnitor`.

## Implementation notes

**The laws of the reindexed algebra are proved by eliminating the transports, not by computing
with them.** Associativity of `negate A` has transports both outside and *inside* the arguments
of the multiplication. The outer ones are removed by `SheafOfModules.heq_gradedCast`, which says
a transported section is heterogeneously equal to the section itself; the inner ones by
`DCAG.heq_apply`, degreewise congruence, applied to the one-variable map obtained by freezing
the other argument. What is left is `A.mul_assoc` at the negated degrees.

**`negate` needs no transport in degree zero.** The unit of `negate A` is the unit of `A`,
because `-(0 : ℤ)` reduces to `0`.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FRF](https://stacks.math.columbia.edu/tag/0FRF)
-/

@[expose] public section

open CategoryTheory Opposite

universe t a v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-! ### The calculus of degree transports -/

/-- **Restriction of the sum of two transported sections and an integer multiple of a third.**
This is the combination of `SheafOfModules.restriction_gradedCast` with additivity of restriction
that the Leibniz rule of a differential graded algebra is read along a covering sieve by; it is
stated as one lemma because the two sides mention the transports at two different objects of the
site, which no sequence of rewrites can relate without naming the families by hand. -/
theorem restriction_gradedCast_add_zsmul (K : ℤ → SheafOfModules.{a} R) {i j k : ℤ}
    (hi : i = k) (hj : j = k) {U V : Cᵒᵖ} (f : U ⟶ V) (c : ℤ) (x : (K i).val.obj U)
    (y : (K j).val.obj U) :
    (K k).val.map f (gradedCast (fun t ↦ (K t).val.obj U) hi x +
        c • gradedCast (fun t ↦ (K t).val.obj U) hj y) =
      gradedCast (fun t ↦ (K t).val.obj V) hi ((K i).val.map f x) +
        c • gradedCast (fun t ↦ (K t).val.obj V) hj ((K j).val.map f y) := by
  subst hi hj
  simp
  rfl

end SheafOfModules

end
