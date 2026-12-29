/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LowDegree/ExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import SchemeTheory.LocalCohomology.LowDegree

/-!
# The localization triangle and the low-degree sequence for local cohomology

Let `I` be a finitely generated ideal of a commutative ring `A` and let `U = Spec A \ V(I)`.
For an `A`-module `M` the counit of the local-cohomology adjunction (Stacks 0A6Q) is a map
`RΓ_{V(I)}(M) ⟶ M` in the derived category of `A`-modules, and its cone is derived sections on
`U`. Taking cohomology of that distinguished triangle produces the five-term sequence
`0 ⟶ H⁰_I(M) ⟶ M ⟶ Γ(U, M̃|U) ⟶ H¹_I(M) ⟶ 0` of Stacks 0DWR.

This file carries the structure that packages the localization triangle together with the two
pieces of data that are not determined by the triangle itself — the identification of the
degree-zero cohomology of the cone with sections on `U`, and the fact that the resulting map
out of `M` is `m ↦ m/1` — and the two naturality results about the maps the triangle produces.

The sheaf of modules associated to a module whose universe is independent of the ring's is built
here as well, on top of the locally fractional sections of
`library/SchemeTheory/LocalCohomology/LowDegree.lean`: the action of the structure sheaf on
those sections is the content of `DCAG.LocalCohomology.sectionsModule`, and
`DCAG.LocalCohomology.associatedSheaf_eq_tilde` records that in a common universe the result
is Mathlib's `AlgebraicGeometry.tilde`.

## Implementation notes

Mathlib's `AlgebraicGeometry.StructureSheaf.sectionsSubalgebraSubmodule` needs
`set_option backward.isDefEq.respectTransparency false` because the instance
`Module ↥(sectionsSubalgebra A U) (Π x : U, Localizations M x)` is only found after unfolding the
coercion of a subalgebra to a subsemiring. Supplying that instance explicitly, as
`DCAG.LocalCohomology.modulePiLocalizedModule`, removes the need for the option, and a single
`change` past the semireducible presheaf of abelian groups does the same for the sheaf condition.

The existence of a `LocalizationTriangleData` is not established here: the counit of Stacks 0A6Q
is obtained from an abstract coreflection, so identifying the cone of the counit with derived
sections on `U` — which is what `LocalizationTriangleData.sectionsIso` and
`LocalizationTriangleData.restriction_eq` record — requires the Čech model of local cohomology
for a finite set of generators of `I`. Everything in this file is stated for a given
`LocalizationTriangleData`.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
* [Stacks Project, Tag 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q)
* [Stacks Project, Tag 08D0](https://stacks.math.columbia.edu/tag/08D0)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The locally fractional sections of the ring act on all dependent families of elements of the
localizations of a module, componentwise. This is the instance that Mathlib's
`AlgebraicGeometry.StructureSheaf.sectionsSubalgebraSubmodule` finds by unfolding the coercion
from subalgebras to subsemirings; naming it makes that definitional step unnecessary. -/
instance modulePiLocalizedModule (M : ModuleCat.{v} A) (U : Opens (PrimeSpectrum.Top A)) :
    Module (StructureSheaf.sectionsSubalgebra A U)
      (∀ x : U, LocalizedModule x.1.asIdeal.primeCompl M) :=
  Subsemiring.instModuleSubtypeMem (StructureSheaf.sectionsSubalgebra A U).toSubsemiring

end DCAG.LocalCohomology
