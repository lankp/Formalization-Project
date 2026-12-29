/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Proper support of an abelian sheaf on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type. An abelian sheaf on the small étale site of `X` has *support proper over `Y`* when its
support, which is a subset of the points of `X`, is closed and proper over `Y` in the sense of
Stacks 0CZD. This is the algebraic-space counterpart of `DCAG.Algebraization.HasProperSupport`
and the condition appearing throughout Stacks 0CZK.

Proper support propagates along containments of supports, because a closed subset of a closed
subset proper over the base is proper over the base (Stacks 0CZE) and a finite union of closed
subsets proper over the base is proper over the base (Stacks 0CZH). That is all clause (1) of
Stacks 0CZK needs, once the support of the sheaf in question is known to sit inside the union of
the two given supports and to be closed.

For a direct sum both facts are available with no further input: the support of a sheaf which
splits sectionwise into two summands is *exactly* the union of the supports of the summands, so
it is closed as soon as the two summands have closed support. The containment is read off the
sections, where the identity `τ = i₁ (p₁ τ) + i₂ (p₂ τ)` bounds the support of a section of the
sum by the supports of the two component sections; the reverse containment is the injectivity of
each inclusion on sections.

## Main definitions

* `AlgebraicGeometry.Space.HasProperSupport`: the support of an abelian sheaf on the small étale
  site of `X`, as a closed subset of the points of `X`, is proper over `Y`.

## Implementation notes

The support is `AlgebraicGeometry.Space.supportOfSheaf`, the support of Stacks 04KA, and the
topology on the point set is `AlgebraicGeometry.Space.pointTopology`, installed as a local
instance. Since the support of a module on an algebraic space is by definition the support of its
underlying abelian sheaf — this is how Stacks 07TZ is stated in
`AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite` — stating everything for
abelian sheaves covers the modules of the source and asks for no quasi-coherence.

Closedness of the support is carried inside `HasProperSupport` as an existential witness rather
than as a separate hypothesis, as on the scheme side, because Stacks 0CZD is a condition on a
*closed* subset. For a module of finite type closedness is automatic by Stacks 07TZ; for a sheaf
produced by one of the remaining clauses of Stacks 0CZK part (1) it has to be supplied, and
establishing it from finite type of the given modules alone would be the finite type closure of
Properties of Spaces, Section 66.30 (Stacks 05VR), which no declaration in this repository
carries. The direct sum clause is free of that prerequisite precisely because for a direct sum
the containment of supports is an equality. The remaining clauses are in
`DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperSupportSerre`, which
avoids the
prerequisite in the same way for an extension — there too the containment is an equality — and
for the image and the cokernel reduces to the quotient clause
`AlgebraicGeometry.Space.hasProperSupport_of_epi`, whose source is of finite type by
hypothesis.

A direct sum is presented by its two inclusions, its two projections and the three identities
they satisfy *on sections over each étale chart*, rather than as a categorical biproduct. The
identities on sections are what the proof consumes, and in this form the statement needs no
preadditive or biproduct instance on the category of abelian sheaves, and applies to a direct
sum of modules through the underlying abelian sheaves without any exactness input on the
forgetful functor.

## References

* [Stacks Project, Tag 0CZK](https://stacks.math.columbia.edu/tag/0CZK)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 0CZH](https://stacks.math.columbia.edu/tag/0CZH)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An abelian sheaf on the small étale site of `X` has *support proper over `Y`* when its
support is a closed subset of the points of `X` which is proper over `Y` in the sense of
Stacks 0CZD. -/
def HasProperSupport (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}) : Prop :=
  ∃ hcl : IsClosed (supportOfSheaf B S hS X F),
    IsProperOver B S hS hX hY f hf (supportOfSheaf B S hS X F) hcl

end AlgebraicGeometry.Space

end
