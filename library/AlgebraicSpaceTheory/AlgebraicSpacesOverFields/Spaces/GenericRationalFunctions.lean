/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericRationalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AffineElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import SchemeTheory.Schemes.Points.FieldValued
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import SchemeTheory.Divisors.Meromorphic.RegularIdealSheaves
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.FinallySmall
public import Mathlib.RingTheory.SimpleRing.Basic
public import SchemeTheory.MoreOnMorphisms.Henselization
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import Preliminaries.SetTheory.OpenCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Category.ULift
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidueField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusDecent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Rational functions at the generic point of an integral algebraic space

Let `X` be an integral algebraic space over a scheme `S`, in the sense of Tag 0AD4. Its point
space is irreducible, and it is sober because the space is decent, so it has a generic point
`η`, a point whose closure is the whole point space. Every dense open subspace of `X` contains
`η`, so the monomorphism from the spectrum of the residue field `κ(η)` of Tag 0EMW factors
uniquely through the domain of every dense-open representative of a rational function.
Pulling the coordinate of a representative back along that factorization is a well-defined
ring homomorphism from the ring `R(X)` of rational functions of Tag 0EMP to `κ(η)`: this is
the comparison of Tag 0END which does not involve the henselian local ring at `η`.

## Main definitions

* `AlgebraicGeometry.Space.genericPoint` is the generic point of an integral algebraic space
  over `S`.
* `AlgebraicGeometry.Space.evalRingHom` is evaluation at the generic point, as a ring
  homomorphism from the rational functions to the field of a field-valued representative of
  that point.
* `AlgebraicGeometry.Space.genericRep` is the chosen monomorphic field-valued representative
  of the generic point, whose field is the residue field of Tag 0EMW.
* `AlgebraicGeometry.Space.rationalFunctionsRingEquiv` is the identification of Tag 0END of
  the ring of rational functions with the residue field at the generic point.
* `AlgebraicGeometry.Space.residueRingEquivOfIsField` identifies a local ring which happens to
  be a field with its own residue field.
* `AlgebraicGeometry.Space.genericNeighborhood` is the elementary étale neighbourhood of the
  generic point produced by Tag 0BBP.
* `AlgebraicGeometry.Space.genericNeighborhoodFieldPoint` is the residue field of an elementary
  étale neighbourhood of the generic point at its marked point, viewed as a field-valued
  representative of that point, and `AlgebraicGeometry.Space.evalNeighborhoodRingEquiv` is the
  resulting identification of the rational functions with that residue field.
* `AlgebraicGeometry.Space.neighborhoodStalkHenselianRingEquiv` identifies the local ring of
  such a neighbourhood at its marked point with the henselian local ring of Tag 0BGW at the
  generic point, and `AlgebraicGeometry.Space.rationalFunctionsHenselianRingEquiv` and
  `AlgebraicGeometry.Space.residueFieldHenselianRingEquiv` are the two remaining
  identifications of Tag 0END, both unconditional: the neighbourhood they are built from is
  `AlgebraicGeometry.Space.genericNeighborhood`, and
  `AlgebraicGeometry.Space.rationalFunctionsHenselianRingEquivOfNeighborhood` is the comparison
  built from an arbitrary one.

## Main results

* `AlgebraicGeometry.Space.isGenericPoint_genericPoint`: the chosen point is generic.
* `AlgebraicGeometry.Space.evalPartial_eq` pins evaluation down on a representative: it is
  computed by *any* factorization of the residue-field morphism through the domain.
* `AlgebraicGeometry.Space.evalRingHom_eq_appTop` computes evaluation on a representable
  presheaf mapping into the domain of a representative, as the pullback of the coordinate of
  the representative along the induced morphism of schemes.
* `AlgebraicGeometry.Space.exists_chart`: an integral algebraic space has a representable
  open chart whose point set contains the generic point, by Tag 086U.
* `AlgebraicGeometry.Space.exists_factor_through_chart`: a morphism whose point set lies in
  that of a representable open chart factors through the chart, by Tag 03IE.
* `AlgebraicGeometry.Space.evaluation_injective_of_closure_eq_univ` and
  `AlgebraicGeometry.Space.exists_evaluation_eq`: on an integral scheme, evaluation at a point
  whose closure is the whole space is injective on sections over any open neighbourhood, and
  every element of the residue field there is the value of such a section.
* `AlgebraicGeometry.Space.isField_residueField_genericPoint`: the residue field at the
  generic point is a field.
* `AlgebraicGeometry.Space.ΓSpecIso_appLE_eq_descResidueField_evaluation`: pulling a regular
  function back along a morphism from the spectrum of a field is evaluating it at the image
  point, read through the homomorphism out of the residue field there, and
  `AlgebraicGeometry.Space.appTop_injective_of_closure_eq_univ`: on an integral scheme that
  pullback is injective as soon as the image point is dense.
* `AlgebraicGeometry.Space.exists_isDenseOpenSubspace_isRepresentable_le`: every dense open
  subspace of an integral algebraic space contains a representable dense open subspace.
* `AlgebraicGeometry.Space.evalRingHom_injective`,
  `AlgebraicGeometry.Space.evalRingHom_surjective` and
  `AlgebraicGeometry.Space.evalRingHom_bijective`: evaluation at the generic point is a
  bijection onto the field of a *monomorphic* field-valued representative of that point.
* `AlgebraicGeometry.Space.rationalFunctionsRingEquiv_toRationalMap` pins the identification
  down: on a dense-open representative it is computed by any factorization of the
  residue-field morphism through the domain.
* `AlgebraicGeometry.Space.isField_rationalFunctions`: **Stacks 0END**, the ring of rational
  functions of an integral algebraic space over `S` is a field.
* `AlgebraicGeometry.Space.isField_neighborhoodStalk_genericPoint`: the local ring of an
  elementary étale neighbourhood of the generic point at its marked point is a field.
* `AlgebraicGeometry.Space.isField_henselianLocalRing_genericPoint`: **Stacks 0END**, the
  henselian local ring at the generic point is a field, and
  `AlgebraicGeometry.Space.bijective_stalkToHenselianLocalRing_genericPoint`: the canonical map
  of Tag 0EMY into it is bijective there.
* `AlgebraicGeometry.Space.rationalFunctionsHenselianRingEquivOfNeighborhood_eq` and
  `AlgebraicGeometry.Space.rationalFunctionsHenselianRingEquivOfNeighborhood_toRationalMap` pin
  the identification with the henselian local ring down: it carries a rational function to the
  canonical image of any element of the local ring whose residue is the value of that function
  at the generic point, computed on a dense-open representative by *any* factorization of the
  residue-field morphism through the domain.

## Implementation notes

The generic point is Mathlib's `genericPoint` for the topology
`AlgebraicGeometry.Space.pointTopology` of Tag 03BX, which applies because the point space of
an integral algebraic space is irreducible by definition and quasi-sober by Tag 03K6. It is
therefore an honest construction rather than a choice out of an existence statement; the
precedent `AlgebraicGeometry.Space.PrimeDivisor.genericPoint` has to choose, because there the
generic point is only recorded existentially inside a structure.

Evaluation is characterized rather than merely constructed. The factorization of the
residue-field morphism through a dense open subspace is produced by Tag 03IE, which is an
existence statement, so `AlgebraicGeometry.Space.genericLiftData` chooses one, in the idiom of
`AlgebraicGeometry.Space.residueFieldHomData`; but the factorization is unique, the inclusion
of an open subspace being a monomorphism, and
`AlgebraicGeometry.Space.evalPartial_eq` therefore computes evaluation from any factorization
at all. That identity is what pins the comparison down.

Evaluation and its ring-homomorphism property are the general construction of
`StacksFrontier/AlgebraicGeometry/Spaces/RationalFunctionsEvaluation.lean` — pullback of rational
functions along a morphism from a site object which factors through every dense open subspace
— specialized to the field spectrum of the representative, whose presenting morphism factors
through every dense open subspace by `AlgebraicGeometry.Space.exists_genericLift`; the value
in the field is read off through `AlgebraicGeometry.Scheme.ΓSpecIso`. That general
construction is in turn built from the characterization of the ring structure in Tag 0EMP
rather than from the construction behind it, because the auxiliary direct limit of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions` is private.

Bijectivity of evaluation, the remaining step of Tag 0END, is proved on a representable dense
open chart through the generic point. Tag 086U provides such a chart inside any dense open
subspace; the scheme representing it is integral, being reduced because reducedness is an
étale-local property and an open immersion is étale, and irreducible because the point of it
below the generic point is dense; and Tag 03E1 identifies the field of a monomorphic
field-valued representative of the generic point with the residue field of the chart at that
point, because the spectrum of that residue field is a second monomorphic representative of
the same point of the chart. Injectivity is then injectivity of evaluation of regular
functions at a dense point of an integral scheme, and surjectivity comes from writing an
element of the residue field as the value of a regular function on a smaller open set and
taking a representable chart inside the dense open subspace that open set cuts out.

The comparison between a pullback of regular functions and an evaluation is stated for schemes
alone, in `AlgebraicGeometry.Space.ΓSpecIso_appLE_eq_descResidueField_evaluation`, and the
factorization of a pullback through an intermediate scheme is isolated in
`AlgebraicGeometry.Space.appTop_appLE_comp`, whose morphism equality is a hypothesis: the
restriction maps of `AlgebraicGeometry.Scheme.Hom.appLE` carry a proof that depends on the
morphism, so rewriting the morphism underneath one is only possible after that equality has
been substituted away.

Two auxiliary facts about the relative affine line are re-proved here: that a point of it is
determined by its coordinate, and that every global section is the coordinate of a point.
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions` establishes both, but as
private
auxiliaries of its construction of the ring structure, so they are not available to import.

The henselian half of Tag 0END needs one input beyond the comparison with the residue field:
nonemptiness of the category of elementary étale neighbourhoods of a point of a decent algebraic
space, which is Tag 0BBP. An integral algebraic space is decent, so that tag applies to the
generic point and `AlgebraicGeometry.Space.genericNeighborhood` is the neighbourhood `E` it
produces; cofilteredness of the category, which Tag 0EMY asks for, then follows from Tag 0BGV.
Over the generic point the local ring of `E` at
its marked point is a field: it is reduced, reducedness being an étale-local property of
schemes, and of Krull dimension zero, because the generic point is a point of codimension zero
by Tag 0ABV and the dimension of the local ring of an algebraic space is measured on an étale
chart by Tag 0BAM. The henselian local ring is a henselisation of that local ring by Tag 0EMY,
and a henselisation of a field is that field — its maximal ideal is generated by the zero ideal
— so the canonical map out of the local ring is bijective. The residue field of `E` at its
marked point is the residue field of that local ring, and it is a monomorphic field-valued
representative of the generic point by the data of Tag 0BGU, so evaluation onto it is bijective;
composing the three bijections identifies the rational functions with the henselian local ring.

Tag 0END is covered by several declarations here rather than one, each registered against the
tag with the clause of it that the declaration accounts for.

## References

* [Stacks Project, Tag 0AD4](https://stacks.math.columbia.edu/tag/0AD4)
* [Stacks Project, Tag 0EMP](https://stacks.math.columbia.edu/tag/0EMP)
* [Stacks Project, Tag 0EMW](https://stacks.math.columbia.edu/tag/0EMW)
* [Stacks Project, Tag 0END](https://stacks.math.columbia.edu/tag/0END)
* [Stacks Project, Tag 0BGU](https://stacks.math.columbia.edu/tag/0BGU)
* [Stacks Project, Tag 0BGV](https://stacks.math.columbia.edu/tag/0BGV)
* [Stacks Project, Tag 0BGW](https://stacks.math.columbia.edu/tag/0BGW)
* [Stacks Project, Tag 0EMY](https://stacks.math.columbia.edu/tag/0EMY)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The generic point of an integral algebraic space -/

/-- The generic point of an integral algebraic space over `S`: its point space is
irreducible, and it is quasi-sober because the space is decent. -/
noncomputable def genericPoint (hX : IsAlgebraicSpace B S hS X)
    (hInt : IsIntegralSpace B S hS X) : points B S hS X :=
  letI : QuasiSober (points B S hS X) :=
    quasiSober_points_of_isDecentSpace B S hS hX hInt.2.1
  letI : IrreducibleSpace (points B S hS X) := hInt.2.2
  _root_.genericPoint (points B S hS X)

/-- The point selected by `AlgebraicGeometry.Space.genericPoint` is a generic point of the
whole point space. -/
theorem isGenericPoint_genericPoint (hX : IsAlgebraicSpace B S hS X)
    (hInt : IsIntegralSpace B S hS X) :
    IsGenericPoint (genericPoint B S hS hX hInt) (Set.univ : Set (points B S hS X)) := by
  let : QuasiSober (points B S hS X) :=
    quasiSober_points_of_isDecentSpace B S hS hX hInt.2.1
  let : IrreducibleSpace (points B S hS X) := hInt.2.2
  exact _root_.genericPoint_spec (points B S hS X)

end AlgebraicGeometry.Space

end
