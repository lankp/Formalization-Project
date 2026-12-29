/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/IsomorphismFunctorRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MoreOnFlatness.Flattening.FreeAtGenericPointsRepresentability
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Representing the isomorphism functor of a module map by a closed subscheme

Let `f : X ⟶ S` be a morphism of schemes and `u : F ⟶ G` a homomorphism of quasi-coherent
modules on `X`.  `DCAG.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor` is the
subterminal functor on schemes over `S` recording where the base change of `u` becomes an
isomorphism.  [Stacks, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF) asserts that, when
`f` and `F` are of finite presentation, `F` is flat and pure relative to `S`, and `u` is
surjective, this functor is represented by a *closed* immersion into `S`, and that the closed
immersion is of finite presentation as soon as `G` is.

The formal content of the assertion, which is independent of the construction, is not restated
here: the functor is subterminal, so a representing morphism is a monomorphism and hence
automatically quasi-separated, and each of the remaining properties holds for *every*
representative as soon as it holds for one, all of this by the generic results of
`StacksFrontier/AlgebraicGeometry/Flatness/Representability.lean`.  What is proved here is a
reformulation of the construction itself
into the vocabulary the source's proof produces: a closed subscheme of `S` is the same thing as
an ideal sheaf on `S`, and a morphism to `S` factors through the closed subscheme cut out by an
ideal sheaf exactly when the ideal sheaf is contained in the kernel of that morphism.  So
representability by a closed immersion is *equivalent* to the existence of an ideal sheaf
`J ⊆ O_S` with

  `u_T` is an isomorphism `↔` `J ≤ ker (T ⟶ S)`

for every `T` over `S`; that ideal sheaf is what the source's devissage ultimately builds, out of
the flattening ideal of Tag 05PE in the affine case with projective sections.  The equivalence is
stated and proved as
`DCAG.Flatness.ModuleMapBaseChangeSituation.exists_isFlatteningIdeal_iff`, so that the
hypothesis of the main theorem below cannot be mistaken for something weaker than its
conclusion: it is the same assertion in concrete terms.  The devissage itself is carried out in
`library/SchemeTheory/MoreOnFlatness/FlatteningFunctor/EtaleLocalRepresentability.lean`, and
Tag 05PF with both of its assertions is
`DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor_finitePresentation`.

Finite presentation of the representing closed immersion is reduced to a single concrete
hypothesis — that the flattening ideal sheaf is finitely generated on every affine open — which
gives all three of its constituents at once.  Local finite presentation comes from
`AlgebraicGeometry.Scheme.IdealSheafData.locallyOfFinitePresentation_subschemeι`, and
quasi-compactness and quasi-separatedness are free, the first because a closed immersion is
affine and the second because a representing morphism is a monomorphism.  Finite generation of
the flattening ideal is the geometric form of the statement that the kernel of `u` is of finite
type, which is where the source's hypothesis that `G` is of finite presentation enters.  Here too
the exact strength of the hypothesis is recorded rather than asserted:
`DCAG.Flatness.ModuleMapBaseChangeSituation.exists_isFlatteningIdeal_fg_iff` proves it
equivalent to the conjunction of the first assertion of Tag 05PF with local finite presentation of
the representing morphism, so what the second theorem below genuinely discharges are
quasi-compactness and quasi-separatedness.  Local finite presentation, from the finite
presentation of `G` alone, is proved through limit preservation (Tags 05MJ(4) and 05LX) in
`DCAG.Flatness.finitePresentation_hom_of_representableBy_isomorphismFunctor`.

## Main definitions

* `DCAG.Flatness.ModuleMapBaseChangeSituation.IsoFactorizationCriterion` is the elementary form
  of the representability assertion: a morphism into the base through which exactly the base
  changes making `u` an isomorphism factor.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.representableByOfIsoFactorizationCriterion` and
  `DCAG.Flatness.ModuleMapBaseChangeSituation.isoFactorizationCriterion_of_representableBy`
  identify the elementary form with `CategoryTheory.Functor.RepresentableBy`.
* `DCAG.Flatness.isomorphismFunctor_representableBy_closedImmersion` and
  `DCAG.Flatness.finitePresentation_of_representableBy_isomorphismFunctor` are the two
  assertions of Tag 05PF in terms of a flattening ideal sheaf, the first for a flattening ideal
  sheaf and the second for a finitely generated one; the theorem itself is
  `DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor_finitePresentation`.

## Implementation notes

The slice-category glue is not rebuilt: `representableByOfSubsingleton` and
`subsingleton_over_hom_of_mono` of
`library/SchemeTheory/MoreOnFlatness/Flattening/FreeAtGenericPointsRepresentability.lean` are
stated for an arbitrary category and are reused verbatim.  They are what makes the naturality
check unnecessary: both `D.isomorphismFunctor.obj (op T)` and `T ⟶ W` are subsingletons when
`W.hom` is a monomorphism, so a natural bijection between them is determined by its mere
existence.

The source's conclusion "of finite presentation" is `AlgebraicGeometry.FinitePresentation` as
pinned down by Tag 01TP, the conjunction of its three constituent morphism properties.

## References

* [Stacks Project, Tag 05PE](https://stacks.math.columbia.edu/tag/05PE)
* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

variable (D : ModuleMapBaseChangeSituation.{u})

/-- The elementary form of the representability assertion for the isomorphism functor: a morphism
`i : Z ⟶ S` such that the base change of `u` to a scheme over `S` is an isomorphism exactly when
the structure morphism of that scheme factors through `i`. -/
abbrev IsoFactorizationCriterion {Z : Scheme.{u}} (i : Z ⟶ D.S) : Prop :=
  ∀ T : Over D.S, D.IsIsomorphismAfterBaseChange T ↔ ∃ g : T.left ⟶ Z, g ≫ i = T.hom

/-- A monomorphism satisfying the factorization criterion represents the isomorphism functor. -/
noncomputable def representableByOfIsoFactorizationCriterion {Z : Scheme.{u}} (i : Z ⟶ D.S)
    (hmono : Mono i) (hi : D.IsoFactorizationCriterion i) :
    D.isomorphismFunctor.RepresentableBy (Over.mk i) :=
  FreeAtGenericPointsSituation.representableByOfSubsingleton _ (Over.mk i) hmono fun T ↦
    (D.isomorphismFunctor_obj_nonempty_iff T).trans <| (hi T).trans
      ⟨fun ⟨g, hg⟩ ↦ ⟨Over.homMk g hg⟩, fun ⟨f⟩ ↦ ⟨f.left, Over.w f⟩⟩

end DCAG.Flatness.ModuleMapBaseChangeSituation
