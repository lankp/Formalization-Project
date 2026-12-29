/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CardinalGeneration/GabberDirected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Directedness of the cardinally generated quasi-coherent subobjects of a module

Gabber's theorem (Stacks 077N) labels three assertions: the cardinal `κ` attached to a scheme,
the *directedness* of the category of quasi-coherent `κ`-generated subobjects of a
quasi-coherent module, and the statement that the canonical cocone of that category is
colimiting.  The first is `DCAG.AlgebraicGeometry.CardinalGeneration.cardinalBound`, already
proved.  This file proves the second, in the shape the source's "directed colimit" is expressed
by: `CardinalGeneratedQuasicoherentSubobject F (cardinalBound X)` is a filtered category.

## Main definitions

* `joinSubobject G H`: the join of two subobjects of a module on a scheme, realized as the
  subobject cut out by the image of `G ⊕ H ⟶ F`.  It is the upper bound used for directedness;
  `Subobject.sup` would do as well, but its underlying object is reached only through the
  thin-skeleton quotient, whereas `joinSubobject` comes with the epimorphism
  `joinEpi` out of the coproduct, which is what both the quasi-coherence and the bound on the
  generators are read off from.

## Main results

* `isCardinalGenerated_of_restrict` and `exists_restrict_generatingSections`: the two
  directions of the scheme-level reading of `IsCardinalGenerated`, namely as an open covering
  together with `κ`-bounded generating sections of the restriction of the module to each
  member.

## Implementation notes

`IsFiltered` needs three things; two of them are free here.  `Subobject F` is a thin category,
so any two parallel morphisms of subobjects are equal and the coequalizing-morphism condition
holds with the identity; and the nonemptiness is the zero subobject `⊥`, whose underlying
object is initial (`CategoryTheory.Subobject.botCoeIsoInitial`) hence quasi-coherent, because
quasi-coherence is closed under colimits of every shape, the empty one included.  All the
content is therefore in the existence of a common upper bound.

Of the three bounds proved beside `cardinalBound`, only `aleph0_le_cardinalBound` is used: the
bound `κ + κ = κ` on the index type `σ.I ⊕ τ.I` of the combined generators needs `κ` infinite,
and nothing else about `cardinalBound X` enters.  The colimit assertion, which is where
`mk_affineOpens_le_cardinalBound` and `mk_sections_le_cardinalBound` are needed, is **not**
proved here.

Several instances are supplied positionally.  `SheafOfModules.GeneratingSections.ofEpi` and
`CategoryTheory.Limits.epi_comp` take their epimorphism as an instance argument, and on
`AlgebraicGeometry.Scheme.Modules` — a `def` for `SheafOfModules X.ringCatSheaf` carrying its
own `Category` instance — instance search does not see through to the epimorphisms produced by
the lemmas below; `gsComp` therefore takes `Epi` as an explicit argument, and
`CategoryTheory.Limits.epi_comp` is applied with its seven leading arguments positional.
`CategoryTheory.Limits.PreservesColimitPair.iso` needs `PreservesColimitsOfSize.{0, 0}`, the
shape `Discrete WalkingPair` living in `Type 0`, so the `.{u, u}` instance that
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` has from its adjunction is shrunk by hand.
Finally, `Cardinal.mk (gs ..).I ≤ κ` must not be attacked by `rw`: the projection `.I` of a
`GeneratingSections` on an open subscheme carries `V.toScheme.ringCatSheaf`, whose type is
`TopCat.Sheaf RingCat _` rather than `CategoryTheory.Sheaf (Opens.grothendieckTopology _) _`,
and the two agree only after unfolding, so instance search inside `rw` fails; the bounds below
are passed as terms, where the defeq is checked at the transparency of term elaboration.

## Not proved here

The remaining assertion of tag 077N, that
`cardinalGeneratedQuasicoherentSubobjectCocone F (cardinalBound X)` is a colimit cocone, is
open.  That is the assertion for which `cardinalBound X` must be adequate, and the route to it
runs through `DCAG.AlgebraicGeometry.GabberColimit.exists_bounded_compatible_family` and
`DCAG.AlgebraicGeometry.GabberColimit.sheafSubmodule`, whose quasi-coherence and bound on
local generators are also still open.  Nothing below uses either of those, so the directedness
assertion is independent of them.

## References

* [Stacks Project, Tag 077N](https://stacks.math.columbia.edu/tag/077N)
* [Stacks Project, Tag 077L](https://stacks.math.columbia.edu/tag/077L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherentFinite

universe u

namespace DCAG.AlgebraicGeometry.CardinalGeneration

/-! ### Generating sections from an epimorphism -/

variable {X : Scheme.{u}}

/-! ### Cardinal generation read on an open covering -/

/-- A module generated, over each member of an open covering, by at most `κ` sections of its
restriction, is `κ`-generated. -/
theorem isCardinalGenerated_of_restrict (M : X.Modules) {I : Type u} (U : I → X.Opens)
    (hU : IsOpenCover U) {κ : Cardinal.{u}}
    (σ : ∀ i, (M.restrict (U i).ι).GeneratingSections)
    (hσ : ∀ i, Cardinal.mk (σ i).I ≤ κ) : IsCardinalGenerated (R := X.ringCatSheaf) M κ :=
  ⟨localGeneratorsDataOfRestrict M U hU σ, hσ⟩

end DCAG.AlgebraicGeometry.CardinalGeneration

end
