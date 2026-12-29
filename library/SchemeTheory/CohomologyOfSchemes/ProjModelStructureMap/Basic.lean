/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# The structure morphism of `Proj R[T₀, …, Tₙ]`, and the Čech finiteness machinery on that model

`AlgebraicGeometry.cohomologyOverField` is the cohomology of a module on a scheme *over a field*
`k`, and it needs a morphism to `Spec k` to say what the `k`-vector space structure is. Mathlib's
structure morphism of a projective spectrum, `AlgebraicGeometry.Proj.toSpecZero`, lands at `Spec`
of the degree-zero part of the grading, which for a polynomial ring is the ring of constants
rather than literally the coefficient ring. This file supplies the one `Spec.map` that closes
that gap and then carries the model-free Čech finiteness machinery of
`library/SchemeTheory/CohomologyOfSchemes/TwistCohomologyFiniteness/Basic.lean` over to `Proj` of a
polynomial ring — the model on which the twisting sheaf `𝒪(d)` and the explicit Čech terms of
[Stacks, Tag 01XT] are described.

**Why this was the missing link.** The finiteness statements of that file are of two kinds. Some
are stated for an *arbitrary* scheme with an arbitrary morphism to `Spec k`, an arbitrary covering
with affine finite intersections and an arbitrary quasi-coherent module; those are
`AlgebraicGeometry.rightDerivedEvaluationCechHomologyIso` and
`AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_finiteDimensional_cechHomology`. The
rest are stated on `AlgebraicGeometry.projectiveSpaceOverRing`, because that is the model whose
structure morphism already goes to `Spec` of the coefficient ring. The model-free ones apply to
`AlgebraicGeometry.Proj` of a polynomial ring as soon as *some* morphism to `Spec k` exists, and
`DCAG.ProjectiveCohomology.projModelToSpec` below is that morphism. Everything after it is a
direct instantiation with no bridging lemma.

**The degree-zero identification is not new.** `DCAG.ProjectiveChart.degreeZeroEquiv` already
identifies the degree-zero part of the total-degree grading of a polynomial ring with the
coefficient ring, and `AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv` does the same in the
other direction at an arbitrary index type. What was absent was the *composite* as a
declaration: a morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R`. The nearest thing in the development was a
local `let` and `have` inside the proof of
`AlgebraicGeometry.locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse`, which builds
exactly this composite for `R = ULift ℤ` and discards it.

## Main definitions

* `DCAG.ProjectiveCohomology.polyDegreeZeroHom`: the coefficient ring as the degree-zero part
  of the total-degree grading, as a map of `CommRingCat`.
* `DCAG.ProjectiveCohomology.projModelToSpec`: **the structure morphism
  `Proj R[T₀, …, Tₙ] ⟶ Spec R`.**

## Main results

The names in this list are relative to the `DCAG.ProjectiveCohomology` namespace where the
fully-qualified form would not fit on a line.

* `DCAG.ProjectiveCohomology.isProper_projModelToSpec`: **the structure morphism is proper**,
  for every commutative ring, and
  `AlgebraicGeometry.isProper_projectiveSpaceOver` (imported): so is the structure
  morphism of the library's model, over every base scheme.

## Implementation notes

**No tag attribute is attached to anything here, and this file proves no tag.** Every projective
statement below carries the Čech computation of [Stacks, Tag 01XT] as an explicit hypothesis, and
the assembly carries the quotient-of-twists clause of [Stacks, Tag 01YS] as `hgen`; neither is in
the development. The vanishing used is the `Proj`-model counterpart
`DCAG.ProjectiveCohomology.isZero_Hgroup_proj_of_lt`, which itself deliberately carries no
attribute because the tag sits on the library-model statement. The finiteness statements below
are the `Proj`-model counterparts of the ones in
`library/SchemeTheory/CohomologyOfSchemes/TwistCohomologyFiniteness/Basic.lean`, and the two models
are
identified only over the integers, so attaching the same tag to both would put one tag on two
unidentified constants.

**Properness is a question of import closure.** Mathlib's
`IsProper (AlgebraicGeometry.Proj.toSpecZero 𝒜)` requires an
`Algebra.FiniteType (𝒜 0) A` instance. That instance *is*
available in this development, twice over — `MvPolynomial.finiteType_of_homogeneousSubmodule_zero`
and an anonymous sibling in `library/SchemeTheory/LimitsOfSchemes/ProjectiveSpace.lean` — so
instance search succeeds at the import surface of
`library/SchemeTheory/CohomologyOfSchemes/ProjectiveCohomology/ModelComparison.lean` and fails at
the
import surface of `TwistCohomologyFiniteness/Basic.lean`, where the failure is real
and its cause is an absent import, not absent mathematics. Nothing below *uses* properness: the
Čech route needs none, which is why the statements here carry no properness hypothesis.

**For the library's model it is an instance, at the other of two `rfl`-equal
spellings.** `AlgebraicGeometry.ProjectiveSpace` and `AlgebraicGeometry.projectiveSpaceOver` are
the same pullback of two `rfl`-equal spellings of the integral model, and
`library/SchemeTheory/LimitsOfSchemes/ProjectiveSpace.lean` registers
`IsProper (ProjectiveSpace n S ↘ S)` as an instance. Indeed
`IsProper (ProjectiveSpace n S ↘ S)` is `inferInstance` and
`IsProper (projectiveSpaceOver n S ↘ S)` is `synthInstanceFailed`, because two `def`-level
`rfl`-equal spellings are different inputs to instance search. Every cohomological statement in
this development is phrased at the second spelling, which is why instance search does not find the
properness there. `AlgebraicGeometry.isProper_projectiveSpaceOver` (in
`library/SchemeTheory/MorphismsOfSchemes/Proper/Projective.lean`) is at that spelling.

**`_root_.SheafOfModules.IsCoherent` is written out.** Inside a namespace beginning `DCAG`, the
relative name `SheafOfModules.IsCoherent` resolves to `DCAG.SheafOfModules.IsCoherent`, which
is a *different constant* from the one the assembly being instantiated consumes. Writing the
relative name compiles the statement about the wrong constant; here it was caught because the
dévissage below feeds its hypotheses straight into that assembly with no bridging lemma, so the
mismatch became a type error instead of a silent success.

**`_root_.SheafOfModules.evaluation` is written out** for the same kind of reason: under
`open AlgebraicGeometry` the relative name resolves to a homonym valued in `CommRingCat`, with
the error appearing at the use site and not at the binder.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ProjectiveCohomology

/-! ### The structure morphism of `Proj R[T₀, …, Tₙ]` -/

variable (R : Type u) [CommRing R]

/-- The coefficient ring of a polynomial ring, viewed inside the degree-zero part of its
total-degree grading: the inverse of `DCAG.ProjectiveChart.degreeZeroEquiv`, which says that a
polynomial homogeneous of degree zero is a constant. -/
def polyDegreeZeroHom (n : ℕ) :
    CommRingCat.of R ⟶ CommRingCat.of (polyGrading R n 0) :=
  CommRingCat.ofHom (DCAG.ProjectiveChart.degreeZeroEquiv R n).symm.toRingHom

/-- The inclusion of the coefficient ring into the degree-zero part of `R[T₀, …, Tₙ]` is an
isomorphism. -/
instance isIso_polyDegreeZeroHom (n : ℕ) : IsIso (polyDegreeZeroHom R n) :=
  ((DCAG.ProjectiveChart.degreeZeroEquiv R n).symm.toCommRingCatIso).isIso_hom

/-- **The structure morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R`**: Mathlib's morphism to the spectrum
of the degree-zero part, followed by the identification of that part with the coefficient ring.

This is the datum the model-free Čech finiteness machinery needs in order to apply to this model
of projective space, `AlgebraicGeometry.cohomologyOverField` being defined only relative to a
morphism to the spectrum of the coefficient field. -/
def projModelToSpec (n : ℕ) :
    AlgebraicGeometry.Proj (polyGrading R n) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (polyGrading R n) ≫ Spec.map (polyDegreeZeroHom R n)

/-- The structure morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R` is `AlgebraicGeometry.Proj.toSpecZero`
followed by `Spec` of `DCAG.ProjectiveCohomology.polyDegreeZeroHom`. -/
theorem projModelToSpec_eq (n : ℕ) :
    projModelToSpec R n =
      Proj.toSpecZero (polyGrading R n) ≫ Spec.map (polyDegreeZeroHom R n) := rfl

/-- **The structure morphism of `Proj R[T₀, …, Tₙ]` is proper**, for every commutative ring `R`.
`AlgebraicGeometry.Proj.toSpecZero` is proper because a polynomial ring in finitely many
variables is of finite type over the degree-zero part of its total-degree grading, and the
remaining factor is an isomorphism. -/
instance isProper_projModelToSpec (n : ℕ) : IsProper (projModelToSpec R n) := by
  rw [projModelToSpec_eq, MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

end DCAG.ProjectiveCohomology

namespace AlgebraicGeometry

/-- **The integral model of projective space is proper over the terminal scheme**, registered as
an instance so that the base-change instances of `AlgebraicGeometry.IsProper` fire on the
library's model. The statement is `AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from`,
which is phrased at `AlgebraicGeometry.ProjectiveSpace.ProjectiveSpaceZ`; the two models of the
integral projective space are the same term. -/
instance isProper_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from.{u} n

end AlgebraicGeometry

end
