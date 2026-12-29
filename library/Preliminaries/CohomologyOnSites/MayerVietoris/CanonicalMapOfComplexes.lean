/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/MayerVietoris/CanonicalMapOfComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.CategoryTheory.Square
public import Preliminaries.Tags.StacksAttribute

/-!
# The canonical map of complexes associated to a square on a ringed site

For a commutative square `E ⟶ Y`, `Z ⟶ X` in a site carrying a sheaf of rings, signed
restriction of sections gives a two-step chain `I(X) ⟶ I(Z) ⊞ I(Y) ⟶ I(E)` whose composite
vanishes.  The zero null-homotopy for that vanishing therefore produces a canonical map from
`I(X)` to the mapping cocone of the second step.

## Main definitions

* `DCAG.MayerVietoris.CanonicalMapOfComplexes.firstMap` is the map `I(X) ⟶ I(Z) ⊞ I(Y)` assembled
  from the two
  restrictions out of `X`.
* `DCAG.MayerVietoris.CanonicalMapOfComplexes.secondMap` is the signed map `I(Z) ⊞ I(Y) ⟶ I(E)`,
  with the minus sign on
  the restriction from `Y`.

## Implementation notes

`CategoryTheory.Square` numbers the four corners `E, Y, Z, X` as `X₁, X₂, X₃, X₄`, so the
square's factorization `sq.fac` is the equality of the two composites `X₄ ⟶ X₁`.  Mathlib's
`CochainComplex.mappingCocone β` is `C(β)[-1]`.

The construction is stated in the `General` namespace for an arbitrary contravariant system
`S : ιᵒᵖ ⥤ (A ⥤ B)` of additive section functors between abelian categories, and a square of
objects of `ι`; the per-corner sections are `S.obj (op U)`, restriction is `S.map f.op`, and
contravariant functoriality of restriction is `S.map_id` and `S.map_comp`.  The site-theoretic
statements are that engine instantiated at `sectionsSystem`, the system of sections functors of
the site, so that nothing about sheaves of modules enters the construction itself.

The sheaf of rings is taken as a `Sheaf J RingCat` rather than extracted from a bundled
ringed site whose structure sheaf is commutative: nothing in these three constructions uses
commutativity, and the commutative case is recovered by instantiating the ring sheaf at the
`RingCat`-valued sheaf underlying the structure sheaf.  The module universe is independent
of the site and ring universes.

Independence of the K-injective representative is reduced to the triangulated five lemma:
`MappingCoconeAux.mapArrowHom_eq_coneMap` identifies the induced map of mapping cocones
with the shift of Mathlib's `CochainComplex.mappingCone.map`, which is the third component
of a morphism of the distinguished cone triangles, and the other two components are
inverted by the localization functor because a homotopy equivalence is carried to a
homotopy equivalence by the degreewise section functors and by binary biproducts.

## References

* [Stacks Project, Tag 0F16](https://stacks.math.columbia.edu/tag/0F16)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w r

namespace DCAG.MayerVietoris.CanonicalMapOfComplexes

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}

/-- Sections over an object form an additive functor on sheaves of abelian groups. -/
theorem sheafSections_obj_additive (U : C) :
    ((sheafSections J AddCommGrpCat.{v}).obj (op U)).Additive where
  map_add := by intros; rfl

end DCAG.MayerVietoris.CanonicalMapOfComplexes

end
