/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ExtendingFunctorsSheaf/OpenSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Extending functors from a full subcategory of schemes: the extension is a sheaf

This is the first part of `StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSheaf`;
it contains the open subobjects of objects of `Sch/S` and their identifications with objects
of the subcategory, and condition (a) for a covering by affine opens
(`existsUnique_glue_of_isZariskiSheafOnSubcategory`). The later parts are
`StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSheaf.Presentations`,
`StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSheaf.AffineSheaf` and
`StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSheaf.ZariskiSheaf`.

Let `S` be a scheme, let `𝒞` be a full subcategory of `Sch/S` satisfying conditions (1) and (2)
of Stacks 0EUW, and let `F : 𝒞ᵒᵖ ⥤ Set` satisfy conditions (a) and (b). The extension
`F' = AlgebraicGeometry.ExtendingFunctors.extension` of `F` to `Sch/S` is constructed in
`StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsExistence` as

`F'(X) = lim_{V → X, V ∈ Aff} colim_{V → V', V' ∈ 𝒞_lfp} F(V')`,

where `Aff` is the subcategory of affine objects lying over an affine open of `S` and `𝒞_lfp` is
the part of `𝒞` locally of finite presentation over `S`. This file proves that `F'` is a Zariski
sheaf on `Sch/S`, which is the analogue of condition (a) for the extension.

## The two steps

The inner colimit `G = colim_{V → V'} F(V')` satisfies the sheaf condition for a finite covering
of an object `V` of `Aff` by affine opens: writing `V = lim_l V_l` as a directed inverse limit of
objects of `𝒞_lfp`, a finite affine open covering of `V` already comes from a finite stage by
Stacks 01Z4, at that stage condition (a) applies to it, and the sheaf condition passes to the
colimit because a directed colimit of sets commutes with finite limits. This is
`isSheafForOpens_affineExtension`.

The outer limit then makes `F'` a Zariski sheaf: for an open covering `{V i}` of `X` and an
object `W` of `Aff` mapping to `X`, the inverse images of the `V i` are covered by finitely many
affine opens of `W`, each of which maps into a single `V i`, and the sections of the `F'(V i)`
over those affine opens glue by the previous paragraph. This is `isZariskiSheaf_extension`.

## Main definitions

* `AlgebraicGeometry.ExtendingFunctors.IsSheafForOpens`: the sheaf condition for one covering of
  an object of `Sch/S` by open subobjects.
* `AlgebraicGeometry.ExtendingFunctors.affineExtensionι`: the leg of the colimit computing the
  extension on affine objects at an arrow into the locally-finitely-presented part.
* `AlgebraicGeometry.ExtendingFunctors.extensionπ`,
  `AlgebraicGeometry.ExtendingFunctors.extensionMk`: the projections of the limit computing the
  extension, and the section of that limit attached to a compatible family.

## Main results

* `AlgebraicGeometry.ExtendingFunctors.exists_lfpPresentation_covering`: a finite covering of an
  affine object over an affine open of `S` by affine opens comes from the least stage of a
  presentation of that object. This is where Stacks 01Z4 enters.
* `AlgebraicGeometry.ExtendingFunctors.exists_openPresentation`: the open subobjects of the
  stages of a presentation over an affine open of the least stage form a presentation of the
  corresponding open subobject of the limit, together with a morphism of inverse systems.
* `AlgebraicGeometry.ExtendingFunctors.isSheafForOpens_affineExtension`: the sheaf condition for
  the colimit formula on a finite covering of an affine object by affine opens.
* `AlgebraicGeometry.ExtendingFunctors.affineExtension_ext`: its separatedness half, in the form
  used repeatedly afterwards.
* `AlgebraicGeometry.ExtendingFunctors.isZariskiSheaf_extension`: the analogue of condition (a)
  for the extension.

## Implementation notes

Coverings are indexed by types in the universe `u` of the schemes; a finite covering is one whose
index type is `Finite`. The index of a presentation is a poset with a least element,
obtained from an arbitrary directed presentation by restricting to the up-set of one index
(`iciIncl`, `isLimitWhiskerIciIncl`); the least element is what lets the opens of the stages be
described as the inverse images of a single open (`openAt`), matching Mathlib's
`AlgebraicGeometry.opensDiagram`, whose index category is identified with the opposite of that
poset by `botToOver`.

Condition (1) produces the objects of the subcategory isomorphic to the affine opens of its
objects only up to isomorphism, so the morphisms of the subcategory attached to an inclusion of
opens carry the chosen isomorphisms with them (`openSubHom`, `openLEHom` and their analogues
`lfpOpenSubHom`, `lfpOpenLEHom` in the locally-finitely-presented part); all the comparisons
between such morphisms are obtained by cancelling the monomorphism underlying the inclusion of
an open subobject (`eq_of_comp_overOpenι`, `eq_of_comp_openSub_eq`, `lfp_eq_of_comp_eq`).

## References

* [Stacks Project, Tag 0EUW](https://stacks.math.columbia.edu/tag/0EUW)
* [Stacks Project, Tag 01Z4](https://stacks.math.columbia.edu/tag/01Z4)
* [Stacks Project, Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.ExtendingFunctors

universe v w u

variable {S : Scheme.{u}}

/-! ### Open subobjects and isomorphisms -/

/-- An isomorphism of objects of `Sch/S` is an isomorphism on underlying schemes. -/
instance isIso_left_of_isIso {X Y : Over S} (f : X ⟶ Y) [IsIso f] : IsIso f.left :=
  inferInstanceAs (IsIso ((Over.forget S).map f))

end AlgebraicGeometry.ExtendingFunctors

end
