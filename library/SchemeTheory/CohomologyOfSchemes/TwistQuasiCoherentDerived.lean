/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistQuasiCoherentDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohomologyHypercohomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison

/-!
# The twists of `ℙⁿ_R` as objects of `D_QCoh`, and their hypercohomology

Let `R` be a commutative ring and `n ≥ 0`, and write `X = ℙⁿ_R = Proj R[T₀, …, Tₙ]`. Serre's
computation of the cohomology of the twisting sheaves, [Stacks, Tag 01XT], is carried out in this
library through the Čech complex of the standard coordinate cover and produces the `R`-module
`DCAG.ProjectiveSpace.Cohomology.twistCohomology R n d q`, the `q`-th classical right derived
functor of global sections at `𝒪_X(d)`.

The duality machinery of `StacksFrontier/AlgebraicGeometry/Duality/`, on the other hand, works in
the quasi-coherent derived category `D_QCoh(𝒪_X)` of
`DCAG.Duality.quasiCoherentDerivedCategory`. This file connects the two:

* it produces `𝒪_X(d)` as an *object* of `D_QCoh(𝒪_X)`, placed in cohomological degree zero; and
* it identifies `twistCohomology R n d q` with the degree-`q` cohomology of unbounded derived
  global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(R)` evaluated at that object.

Both halves are what the Stacks project's computation of the twisted inverse image on projective
space, [Stacks, Tag 0A9W], consumes: there the asserted isomorphism `f^*ℒ(-n-1)[n] ≅ a(𝒪_Y)` is
tested against the generators `𝒪_X, 𝒪_X(-1), …, 𝒪_X(-n)` of `D_QCoh(𝒪_X)` of
[Stacks, Tag 0A9V], and the groups the test produces are the cohomology modules of twists that
Serre's computation evaluates.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.globalSectionsOver_projToSpecCoeff` — `R`-linear global
  sections along the structure morphism `ℙⁿ_R ⟶ Spec R` are sections over `⊤` with scalars
  restricted along `DCAG.ProjectiveSpace.Cohomology.coeffScalar`.

## Implementation notes

*The derived-category model.* `DCAG.Duality.quasiCoherentDerivedCategory` is a full subcategory
of `DerivedCategory X.Modules`, and the model taken here is the locally small one of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, whose instances
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` and `ModuleCat.hasDerivedCategory` are
global and apply with no hypothesis. That is the model in which `D_QCoh(𝒪_X)`, its direct sums,
Brown representability and the right adjoint of [Stacks, Tag 0A9E] live, so it is the model the
comparison has to be stated at. `CategoryTheory.HasDerivedCategory.standard` is used by
`library/SchemeTheory/CohomologyOfSchemes/SerreComputation.lean` and
`library/SchemeTheory/CohomologyOfSchemes/ProjectiveCohomology/ModelComparison.lean`, but only as a
*local*
instance, so nothing of it reaches this module: `DCAG.ProjectiveSpace.Cohomology.twistCohomology`
is a classical right derived functor, computed from injective resolutions in the abelian category
`X.Modules`, and mentions no derived category at all. So no isomorphism is transported between
the two models here, and the obstruction recorded in
`StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedModelCrossing.lean` is not met.

*Quasi-coherence.* The twisting sheaves are invertible, a polynomial ring being generated in
degree one, hence quasi-coherent — `DCAG.ProjectiveCohomology.isQuasicoherent_twistingSheaf`.
That a quasi-coherent module placed in degree zero lies in `D_QCoh` is the general
`DCAG.Duality.DerivedPushforward.derivedCategoryB_singleFunctor_obj`; nothing about `Proj` is
used for it.

*The two steps of the comparison.* `AlgebraicGeometry.globalSectionsOver` of the structure
morphism is evaluation on `⊤` followed by restriction of scalars along the structure map, and the
structure map *is* `DCAG.ProjectiveSpace.Cohomology.coeffScalar` — that is
`DCAG.ProjectiveSpace.Cohomology.ΓSpecIso_inv_comp_appTop_hom_eq_coeffScalar`, which holds by
`rfl`. So the comparison is

1. restriction of scalars pulled out of the right derived functor, which is legitimate because
   restriction of scalars is exact — `DCAG.Duality.rightDerivedCompRestrictScalarsIso`; and
2. the identification of the degree-`q` cohomology of a total right derived functor at an object
   in degree zero with the `q`-th classical right derived functor —
   `DCAG.Duality.rightDerivedGlobalSectionsIsoDerivedCohomology`.

No `@[stacks]` attribute is attached. Nothing here is a new reading of a source result: the
cohomology computation it quotes is the already-registered covering set of [Stacks, Tag 01XT],
and the comparison itself is a change of spelling, not a lemma of the Stacks project.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.ProjectiveCohomology (polyGrading isQuasicoherent_twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-! ### Serre's computation against derived global sections -/

/-- **`R`-linear global sections along `ℙⁿ_R ⟶ Spec R` are sections over `⊤` with scalars
restricted along `DCAG.ProjectiveSpace.Cohomology.coeffScalar`.** The two differ only in how
the structure map `R → Γ(ℙⁿ_R, 𝒪)` is spelled, and
`DCAG.ProjectiveSpace.Cohomology.ΓSpecIso_inv_comp_appTop_hom_eq_coeffScalar` says those
spellings are the same homomorphism. -/
theorem globalSectionsOver_projToSpecCoeff :
    AlgebraicGeometry.globalSectionsOver (projToSpecCoeff R n) =
      DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading R n)) ⊤ ⋙
        ModuleCat.restrictScalars.{u} (coeffScalar R n) :=
  rfl

end DCAG.ProjectiveSpace.Cohomology

end
