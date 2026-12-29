/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/CanonicalSheafCertificate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.LinearAlgebra.BilinearMap
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace

/-!
# The canonical certificate of the derived tensor product on a ringed space

`AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring` reads the Tor-amplitude vocabulary
of Stacks 08CG against a derived tensor product supplied together with the datum that pins it
down: a comparison with termwise underived tensoring exhibiting each `- ⊗^{L} ℱ[0]` as the
*total left derived functor* of `- ⊗ ℱ`. This file constructs that certificate for the genuine
derived tensor product of Stacks 06YU on a ringed space.

The construction is the ringed-space analogue of
`DCAG.TorAmplitude.canonicalCertifiedDerivedTensoring`, and it is shorter: the
ringed-site structure of Stacks 06YU already carries a canonical map `toTensor` to the total
tensor complex which is invertible as soon as the *left* factor is K-flat, so no resolution of
the second variable is needed. What remains is to identify `Tot(K ⊗ ℱ[0])` with `K ⊗ ℱ` read
degreewise, and to turn "invertible on K-flat complexes" into the universal property. The latter
is Stacks 06Y6 read at the sheaf level: the K-flat complexes resolve every complex (Stacks 06YS)
and the quasi-isomorphisms of the homotopy category admit a right calculus of fractions, so a
comparison invertible on the resolving class is the counit of the total left derived functor.

## Implementation notes

`AlgebraicGeometry.RingedSpace.certifiedDerivedSheafTensoringOfFirstProjection` is the other
certificate in the tree, and it is degenerate: by
`AlgebraicGeometry.RingedSpace.hasTorAmplitudeIn_firstProjection_iff` its Tor amplitude sees only
the cohomology of the object. A statement universally quantified over certificates is therefore
strictly stronger than Stacks 08CG and, for the properties Stacks 069C and Stacks 0DI0 compare,
false. The certificate below is what lets those statements name the genuine operation instead.

**Why the name carries `OfResolvingComplexes`.**
`AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoring`, in
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate`,
certifies the same
derived tensor product at the same type and with the same `tensor` and `derivedTensor` fields.
The two differ in the `comparison` datum, which is data and not a proof: there it is
`DCAG.DerivedTensor.RingedSite.sheafTensorComparison`, built from the ringed-site structure's
`toTensor` followed by `CochainComplex.KFlatBifunctor.totalSingleNatIso`, with the universal
property obtained along `CategoryTheory.DerivedCategory.Qh` and carried back to
`CategoryTheory.DerivedCategory.Q`; here it is
`AlgebraicGeometry.RingedSpace.canonicalSheafTensorComparison`, built from
`HomologicalComplex.map₂SingleRightNatIso`, with the universal property obtained from
`CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolvingComplexes`.
The two comparisons are the same map of the same functors, but `rfl` does not see it: the
inverses of the two natural isomorphisms are extracted through unexposed definitions (`inv`,
`Limits.getColimitCocone`), so the two certificates are not interchangeable definitionally and
must not be merged by renaming one to the other. Tor amplitude and finite Tor dimension read at
either are nevertheless the same propositions, since both predicates mention only
`derivedTensor`; unifying the two constructions is a dedup target.

Three spellings of the category of `𝒪_X`-modules meet here and are definitionally equal:
`StrictlyPerfect.OXMod X`, `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X` and
`DCAG.DerivedTensor.RingedSite.Modules X.sheaf`. Statements are written at the first, which is
the one `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring` uses; the
`HasDerivedCategory` instance has to be seated by hand at the third, because an instance proved
at one spelling of a non-reducible definition does not fire at another. For the same reason
invertibility of `toTensor` at a K-flat left factor is proved once in the site vocabulary, where
`R` is a variable: at `R := X.sheaf` the structure sheaf enters through `TopCat.Sheaf`, and the
resulting statement is not type-correct at the transparency `rewrite` builds its motive with.

The resolving-class criterion is stated here over an arbitrary abelian category rather than
specialised to sheaves of modules, because the argument uses nothing about the category: it is
the passage from the homotopy category, where the quasi-isomorphisms admit a right calculus of
fractions, back to complexes, where they do not. The `ModuleCat` instance of the same argument
lives in `Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings`; unifying the two is a dedup target.

## References

* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  TopologicalSpace
open StrictlyPerfect

/-! ### The canonical certificate on a ringed space -/

namespace AlgebraicGeometry.RingedSpace

universe u d

variable (X : RingedSpace.{u, u})

/-- Tensoring on the right with a fixed `𝒪_X`-module is additive, because `⊗_{𝒪_X}` is additive
in its first variable. -/
instance sheafTensor_flip_additive (F : OXMod.{u, u} X) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj F).Additive :=
  haveI := KFlatDerivedPullback.sheafTensor_additive X
  { map_add := fun {_ _ f g} =>
      congrArg (fun α => NatTrans.app α F)
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            X.sheaf).map_add (f := f) (g := g)) }

-- `HasDerivedCategory` at the spelling of Stacks 06YU: the type is `OXMod X` by `rfl`, but
-- `structureSheafOfRings` is not reducible, so an instance proved at one spelling does not fire
-- at the other. Seated here, not restated.
end AlgebraicGeometry.RingedSpace

end
