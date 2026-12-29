/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/IsoLocusAffineTests.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.EtaleLocalRepresentability
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.IsomorphismLimit
public import SchemeTheory.MoreOnFlatness.IsomorphismFunctorRepresentability
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over

/-!
# The isomorphism locus of a module map is detected on affine test schemes

Let `f : X ⟶ S` be a morphism of schemes and `u : F ⟶ G` a homomorphism of quasi-coherent
modules on `X`.  `DCAG.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor` is the
subterminal functor on schemes over `S` recording where the base change of `u` becomes an
isomorphism.

An ideal sheaf on the base cutting out the isomorphism locus on affine schemes over the base cuts
it out on all of them: containment of the ideal sheaf in the kernel of a structure morphism is
equivalent to factoring through the closed subscheme it cuts out, and that criterion is tested on
an affine open cover, where the isomorphism condition is Zariski local — a special case of the
fpqc sheaf property of Tag 05MJ.  This is the form in which the flattening ideal of Tag 05PE
presents itself.

The two assertions of Tag 05PF are then assembled.  Representability by a closed immersion is the
devissage carried out in
`DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor`.  Finite presentation
of a representing closed immersion needs no hypothesis beyond the source's own: the functor is
limit preserving in the sense of Tag 05LX when `F` is of finite type and `G` of finite
presentation, by Tag 05MJ(4), so its representing morphism is locally of finite presentation by
Tag 01ZC; quasi-compactness holds because a closed immersion is affine, and quasi-separatedness
because a representing morphism is a monomorphism.

## Main results

* `DCAG.Flatness.isomorphismFunctor_representableBy_closedImmersion_of_affineTests` and
  `DCAG.Flatness.finitePresentation_hom_of_representableBy_isomorphismFunctor`: the two
  assertions of Tag 05PF, separately.

## Implementation notes

The values of `isomorphismFunctor` lie in `Type 0` while the morphisms of `Over S` lie in
`Type u`, so the comparison with a functor of points goes through
`CategoryTheory.uliftFunctor`; `CategoryTheory.Functor.RepresentableBy` is universe
heterogeneous, so the lifted representability is built by transporting the bijections along
`Equiv.ulift`.

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
* [Stacks Project, Tag 05PE](https://stacks.math.columbia.edu/tag/05PE)
* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness

/-- The isomorphism-after-base-change functor of a surjection from a finitely presented, flat and
pure module is represented by a closed immersion into the base: the first assertion of Tag 05PF,
which together with the second is
`DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor_finitePresentation`.

The representing closed subscheme is cut out by an ideal sheaf which it suffices to exhibit on
*affine* schemes over the base, by
`DCAG.Flatness.ModuleMapBaseChangeSituation.isFlatteningIdeal_of_isFlatteningIdealOnAffines`;
étale localization on the base reduces the construction to an affine situation whose module of
sections is projective, where the ideal sheaf is the flattening ideal of Tag 05PE.  That
devissage is
`DCAG.Flatness.exists_closedImmersion_representableBy_isomorphismFunctor`. -/
theorem isomorphismFunctor_representableBy_closedImmersion_of_affineTests
    (D : ModuleMapBaseChangeSituation.{u})
    [LocallyOfFinitePresentation D.f] [QuasiCompact D.f] [QuasiSeparated D.f]
    [D.F.IsFinitePresentation] [D.F.IsFiniteType] [Epi D.hom]
    (hflat : IsFlatOver D.f.toLRSHom.toShHom D.F)
    (hpure : IsPureRelative D.f D.F) :
    ∃ W : Over D.S, IsClosedImmersion W.hom ∧
      Nonempty (D.isomorphismFunctor.RepresentableBy W) :=
  exists_closedImmersion_representableBy_isomorphismFunctor D hflat hpure

end DCAG.Flatness

end
