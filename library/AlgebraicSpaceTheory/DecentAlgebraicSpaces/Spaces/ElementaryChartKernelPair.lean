/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ElementaryChartKernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairOpenExtension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# The kernel pair of an étale chart which is an isomorphism off an open subspace

Let `f : V ⟶ X` be an étale morphism from an object of the site to a presheaf, with kernel
pair `s, t : R ⟶ V` represented by an object of the site. Let `U ⊆ X` be a subfunctor with
inverse image `W ⊆ V`, an open subscheme, and let `T ⊆ X` be a subfunctor whose points are the
complement of those of `U`, over which `f` is an isomorphism: `V ×_X T ⟶ T` is an isomorphism.
Then the scheme `R = V ×_X V` is the union of the diagonal copy of `V` and of the inverse image
of `W` under either projection, which is `W ×_U W`.

Consequently two morphisms `a, b : Y ⟶ V` with the same image in `X` are, locally on `Y`,
either equal or both factor through `W` with the same image in `U`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

end AlgebraicGeometry.Space

end
