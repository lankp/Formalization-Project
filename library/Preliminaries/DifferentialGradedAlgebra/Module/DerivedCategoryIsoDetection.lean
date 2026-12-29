/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryIsoDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.Tags.StacksAttribute

/-! # Cohomology detects isomorphisms in the derived category

Let `(A, d)` be a differential graded algebra over a commutative ring `R`. A morphism of
`D(A, d)` is an isomorphism exactly when degree-zero cohomology of each of its shifts is an
isomorphism of `R`-modules — that is, when it is an isomorphism on cohomology in every degree.

This is the step "it suffices to show that `H^n(M) → H^n(M')` is an isomorphism for all `n`" used
throughout the chapter, and in particular in the proof of [Stacks, Tag 09R9]. The library's form of
Tag 09KW gives it for morphisms *represented by a homomorphism of differential graded modules*
(`DifferentialGradedModule.degreeZeroHomology_shift_map_isIso_iff`, read through
`DifferentialGradedModule.acyclic_trW_eq_quasiIsomorphisms'`); what is proved here is the statement
for an arbitrary morphism of `D(A, d)`, which is what a consumer applying it to the unit of an
adjunction needs.

## Main results

* `DifferentialGradedModule.quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology`: on
  `K(A, d)`, a morphism is a quasi-isomorphism exactly when degree-zero cohomology of each of its
  shifts is an isomorphism.

## Implementation notes

*On `K(A, d)` this is the homological-kernel criterion.* Degree-zero cohomology is a homological
functor on the homotopy category
(`DifferentialGradedModule.degreeZeroHomologyOnHomotopy_isHomological`), the acyclic modules are
its homological kernel
(`DifferentialGradedModule.homologicalKernel_degreeZeroHomology_eq_acyclic`), and the
quasi-isomorphisms are the morphisms attached to that subcategory
(`DifferentialGradedModule.acyclic_trW_eq_quasiIsomorphisms'`). So the statement is
`CategoryTheory.Functor.mem_homologicalKernel_trW_iff` for the tautological shift sequence, and
it holds for *every* morphism of `K(A, d)` with no representability assumption.

*On `D(A, d)` it is the calculus of fractions.* An arbitrary morphism of the localization is not
of the form `Q(g)`; but the quasi-isomorphisms have a left calculus of fractions
(`DifferentialGradedModule.quasiIsomorphisms_hasLeftCalculusOfFractions'`), so after transporting
along `CategoryTheory.Functor.objObjPreimageIso` at both ends,
`CategoryTheory.Localization.exists_leftFraction` writes the morphism as `Q(f)` followed by the
inverse of `Q(s)` with `s` a quasi-isomorphism.
Both the hypothesis and the conclusion are insensitive to composing with an isomorphism, so the
statement reduces to the one for `Q(f)`, and then to the one for `f` on `K(A, d)` — the passage
across the localization being `DifferentialGradedModule.degreeZeroCohomologyOnLocalizationIso'`
together with the shift comparison of the localization functor.

## References

* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW); it is used in this form
  in the proof of [Tag 09R9](https://stacks.math.columbia.edu/tag/09R9).
-/

@[expose] public noncomputable section

open CategoryTheory

/- This file is stated against the admissible-sequence pretriangulated structure of Tag 09KH,
which is not an instance; it is activated here explicitly. -/
attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- **Cohomology detects quasi-isomorphisms on the homotopy category.** A morphism of `K(A, d)` is
a quasi-isomorphism exactly when degree-zero cohomology of each of its shifts is an isomorphism.
No representability is assumed of the morphism. -/
@[stacks 09KW "cohomology detects quasi-isomorphisms"]
theorem quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology {X Y : HomotopyCategory A}
    (g : X ⟶ Y) :
    quasiIsomorphisms' A g ↔
      ∀ n : ℤ, IsIso ((degreeZeroCohomologyOnHomotopy' A).map (g⟦n⟧')) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms' A,
    ← homologicalKernel_degreeZeroHomology_eq_acyclic A]
  let := degreeZeroHomologyOnHomotopy_isHomological A
  let : (degreeZeroHomologyOnHomotopy A).ShiftSequence ℤ :=
    Functor.ShiftSequence.tautological _ ℤ
  exact (degreeZeroHomologyOnHomotopy A).mem_homologicalKernel_trW_iff g

end DifferentialGradedModule

end
