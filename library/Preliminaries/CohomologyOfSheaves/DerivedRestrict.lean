/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherentIso
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison

/-!
# Restriction to an open subspace on derived categories of `𝒪`-modules

Restriction of `𝒪_X`-modules to an open subspace `U` of a ringed space `X`,
`AlgebraicGeometry.RingedSpace.restrictModules`, is an exact functor: it is additive, it
preserves finite limits and it preserves finite colimits. It therefore induces a triangulated
functor `D(𝒪_X) ⥤ D(𝒪_{X|U})`, and this file gives that functor a name,
`AlgebraicGeometry.RingedSpace.derivedRestrictModules`, together with the properties its
consumers need: it commutes with the shift, it is triangulated, it carries distinguished
triangles to distinguished triangles, and it is computed termwise on an object in the image of
the localization functor `DerivedCategory.Q`.

The reason for the name is the same as for
`AlgebraicGeometry.RingedSpace.derivedPushforwardOXMod`: statements in the derived category of
an open subspace are expensive to elaborate and the development must not end up with several
spellings of this one functor. Here the three exactness facts are global instances with no
hypotheses, so there is exactly one functor to speak of, and
`derivedRestrictModules` is its canonical name; consumers should use it rather than writing
`(restrictModules X U).mapDerivedCategory`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedRestrictModules` is `(·)|_U : D(𝒪_X) ⥤ D(𝒪_{X|U})`.
* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesFactors` says it is computed by applying
  `restrictModules` in each degree.
* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso` is that identification at a
  single complex, written with `AlgebraicGeometry.RingedSpace.restrictComplex`.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derivedRestrict` is Stacks
  08CC part (1) phrased through `derivedRestrictModules`: an object of `D(𝒪_X)` which has a
  strictly perfect approximation in degrees above `m` on a neighbourhood of every point, *the
  approximation being a morphism into the derived restriction of the object itself*, is
  `m`-pseudo-coherent.

## Implementation notes

Exactness is not reproved here. Additivity is
`AlgebraicGeometry.RingedSpace.restrictModules_additive` and the two halves of exactness are
`AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits` and
`AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits`, all three already
available: restriction is restriction to the slice `Over U` of the site of opens followed by
Mathlib's equivalence `TopologicalSpace.Opens.sheafOfModulesEquivOver`, the slice restriction
preserves finite limits and has a left adjoint, and an equivalence preserves everything. What
this file adds is the derived functor and its interface.

`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derivedRestrict` is the shape in
which an argument living in the derived category consumes Stacks 08CC part (1): the existing form
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derived_approximation` asks for
approximations of `DerivedCategory.Q.obj (restrictComplex K U)` for an explicitly chosen complex
representative `K` of the object, whereas an argument by induction on a distinguished triangle
produces approximations of `(derivedRestrictModules X U).obj E` and has no representative in
hand. The representative is supplied here by essential surjectivity of `DerivedCategory.Q` and
the approximation is transported along `derivedRestrictModulesObjQIso`.

Every binder is written at the `StrictlyPerfect.OXMod` spelling of the category of
`𝒪`-modules, so that all instance synthesis happens in this file; see the implementation notes
of `library/Preliminaries/CohomologyOfSheaves/PushforwardOXMod.lean` for why that matters.

The derived category of `X` and the derived categories of its open subspaces are hypotheses
with independent universes, as everywhere in this development.

## References

* [Stacks Project, Lemma 20.46.9 (Tag 08CC)](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Definition 20.46.4 (Tag 08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Lemma 20.49.2 (Tag 09VA)](https://stacks.math.columbia.edu/tag/09VA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

/-! ### The derived restriction functor -/

section Functor

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)
  [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- **Restriction to an open subspace on derived categories**, `(·)|_U : D(𝒪_X) ⥤ D(𝒪_{X|U})`.

Restriction of `𝒪_X`-modules to `U` is exact
(`AlgebraicGeometry.RingedSpace.exactFunctor_restrictModules`), so it induces a functor on
unbounded derived categories with no resolution at all.

This is the canonical name for that functor. The three exactness facts it is built from are
global instances with no hypotheses, so there is no freedom in the construction and no reason
for a consumer to rebuild `CategoryTheory.Functor.mapDerivedCategory` with its own `haveI`;
doing so would produce a term that is not *provably* equal to this one, because
`CategoryTheory.Limits.PreservesFiniteColimits` is data rather than a proposition. -/
public def derivedRestrictModules :
    DerivedCategory (OXMod.{u, u} X) ⥤
      DerivedCategory (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) :=
  (restrictModules X U).mapDerivedCategory

/-- `(·)|_U` commutes with the shift on derived categories. -/
public instance commShift_derivedRestrictModules : (derivedRestrictModules X U).CommShift ℤ :=
  inferInstanceAs ((restrictModules X U).mapDerivedCategory.CommShift ℤ)

/-- `(·)|_U` is a triangulated functor. -/
public instance isTriangulated_derivedRestrictModules :
    (derivedRestrictModules X U).IsTriangulated :=
  -- The module universe of `restrictModules` is not determined by its explicit arguments, and
  -- the argument of `inferInstanceAs` is elaborated on its own, so it is written out here.
  inferInstanceAs ((restrictModules.{u, u} X U).mapDerivedCategory.IsTriangulated)

/-- The derived restriction of a complex of `𝒪_X`-modules is the restricted complex: on an
object in the image of the localization functor `DerivedCategory.Q`, `(·)|_U` is computed
degreewise by `AlgebraicGeometry.RingedSpace.restrictModules`.

This is `CategoryTheory.Functor.mapDerivedCategoryFactors`, and it is what connects the derived
statement of pseudo-coherence to the complex-level one. -/
public def derivedRestrictModulesFactors :
    DerivedCategory.Q ⋙ derivedRestrictModules X U ≅
      (restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (restrictModules X U).mapDerivedCategoryFactors

/-- `AlgebraicGeometry.RingedSpace.derivedRestrictModulesFactors` at a single complex, with the
restricted complex written as `AlgebraicGeometry.RingedSpace.restrictComplex`.

That spelling is the one `AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom` and
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derived_approximation` use, and it
is not syntactically the one `derivedRestrictModulesFactors` produces, so the identification is
given its own name. -/
public def derivedRestrictModulesObjQIso (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (derivedRestrictModules X U).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (restrictComplex K U) :=
  (derivedRestrictModulesFactors X U).app K

end Functor

end AlgebraicGeometry.RingedSpace

end
