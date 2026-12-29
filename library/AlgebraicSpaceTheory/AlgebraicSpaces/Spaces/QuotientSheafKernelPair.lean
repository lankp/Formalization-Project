/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafKernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Logic.Relation
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.GroupoidRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafLocallySurjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous

/-!
# A relation is the kernel pair of the projection onto its quotient sheaf

Let `j : R ⟶ U ×_S U` be an internal equivalence relation of schemes over `S` and let
`F : C ⥤ Over S` restrict the functor of points to a site `C`.  The relation is the kernel
pair of the projection of `U` onto the quotient **presheaf**
(`AlgebraicGeometry.Space.quotientPresheaf_isPullback`), because over each test object the
quotient presheaf is a pointwise quotient of sets.  If the functors of points of `R` and of
`U` are already sheaves on `C`, the projection onto the quotient *sheaf* has the same kernel
pair (`DCAG.Groupoids.isPullback_toQuotientSheaf_self`): sheafification is a left exact
localization and the two outer objects of the square are unchanged by it.

No algebraicity hypothesis on the quotient is needed.  This distinguishes the statement from
`AlgebraicGeometry.Space.quotientMap_isPullback`, which is about the Yoneda spelling of the
same projection on the big fppf site and assumes that the quotient is an algebraic space in
order to produce the representable kernel pair of Stacks 02WV.

## Main results

* `DCAG.Groupoids.pointsIsoYoneda`: for a fully faithful `G`, the functor of points of
  `G.obj X` restricted along `G` is the presheaf represented by `X`.

## Implementation notes

The sheaf conditions are discharged on the big fppf site by
`AlgebraicGeometry.BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj`, which holds for an
arbitrary `S`-scheme and not only for an object of the size-bounded site; so the relation
scheme is not required to lie in the site.

`DCAG.Sites.isPullback_of_locallyRelated` takes a different route to the same conclusion, and
it is the one that applies when the quotient is not given as a sheafification: the pullback
square is produced from its universal property, so no pointwise description of limits in a
category of presheaves is needed. The lifted map is assembled componentwise out of the unique
sections of `DCAG.Sites.existsUnique_of_locallyRelated`, and its naturality as well as the
uniqueness clause of the universal property are both instances of that uniqueness. Joint
injectivity of the two maps is taken as a pointwise hypothesis rather than as monicity of a map
into a product, so that the statement applies to sites with no binary products;
`DCAG.Sites.eq_of_mono_prodLift` derives it from monicity where products do exist.

`DCAG.Groupoids.relSieve_mem_of_toQuotientSheaf_apply_eq` constrains the site to `C : Type u`
with `Category.{u} C`, that being the shape in which
`CategoryTheory.Presheaf.isLocallyInjective_toSheafify` is stated for presheaves of types.
`DCAG.Groupoids.exists_cover_rel_of_toQuotientSheaf_apply_eq` proves the same thing with
`CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective` in place of that constraint, which
is what carries local injectivity of `CategoryTheory.toSheafify` to a presheaf valued in a
universe unrelated to the site's, and which holds automatically when the two agree. The
constraint matters because `AlgebraicGeometry.BigFppfOver`, a slice of a full subcategory of
`AlgebraicGeometry.Scheme`, is a category of type `Type (u + 1)` with morphisms in `Type u`, and
so does not satisfy it.

## References

* [Stacks Project, Tag 00WQ](https://stacks.math.columbia.edu/tag/00WQ)
* [Stacks Project, Tag 022P](https://stacks.math.columbia.edu/tag/022P)
* [Stacks Project, Tag 02VG](https://stacks.math.columbia.edu/tag/02VG)
* [Stacks Project, Tag 02WV](https://stacks.math.columbia.edu/tag/02WV)
* [Stacks Project, Tag 045Y](https://stacks.math.columbia.edu/tag/045Y)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG.Groupoids

variable {C : Type u} [Category.{v} C]

/-- For a fully faithful functor `G : C ⥤ D`, the functor of points of `G.obj X` restricted along
`G` is the presheaf on `C` represented by `X`. This is the comparison between a presheaf on a
site whose objects are schemes over a base and a presheaf on a slice of the site's own ambient
category. -/
@[simps!]
noncomputable def pointsIsoYoneda {D : Type u} [Category.{v} D] (G : C ⥤ D) [G.Full]
    [G.Faithful] (X : C) : G.op ⋙ yoneda.obj (G.obj X) ≅ yoneda.obj X :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.symm)
    (fun f => by
      ext g
      exact (Functor.FullyFaithful.ofFullyFaithful G).map_injective (by simp))

end DCAG.Groupoids

end
