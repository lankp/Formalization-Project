/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/MapDescentStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.HomGlue
/-!
# Carrying a canonical descent of a morphism forward to every later stage

The conclusion of [Stacks Project, Tag 01ZR] (2) pins the descended morphism by the *canonical*
identification `DCAG.AlgebraicGeometry.ModuleLimits.canHom` of the iterated pullback with the
pullback of the composite, and that is also the shape in which
`StacksFrontier/AlgebraicGeometry/ModuleLimits/MapDescentChart.lean` produces the descent of a
morphism over one affine chart of a stage.  A Zariski glueing of such local descents has to
compare the data obtained over the different charts, which can only be done after refining the
finitely many stages they live over to a single one.  This file supplies that refinement.

The only mathematical input is the pseudofunctoriality of the pullback functor:
the pentagon `AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity` says exactly that
`canHom` for a composite transition morphism factors as the two `canHom`s of its factors, which is
`canHom_comp` below, and everything else is naturality.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.canNatIso`: `canHom` as a natural isomorphism of functors.

## Implementation notes

`canHom` is an isomorphism — both of its factors are — and `canNatIso` records that, which is what
lets the canonical descent equation be solved for the descended morphism.  It is not folded into
`canHom` itself: the conclusion of the tag is stated with the morphism, and
`library/SchemeTheory/LimitsOfSchemes/CanonicalDescent.lean` proves it in that form.

`exists_canonical_of_terminal_base` is stated with the morphism `k ⟶ Over.mk (𝟙 i)` as an argument
rather than as `CategoryTheory.Over.homMk k.hom (by simp)`.  The two agree — `Over.mk (𝟙 i)` is
terminal in `Over i`, which is `over_hom_terminal_ext` — and taking it as an argument is what keeps
the statement usable: a caller that has built the morphism in its own way does not have to
transport along an equality of morphisms of `Over i` to apply the result.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

/-! ### The canonical identification as an isomorphism -/

/-- `DCAG.AlgebraicGeometry.ModuleLimits.canHom` as a natural isomorphism: the iterated pullback
along `q` and `g` is the pullback along the composite. -/
noncomputable def canNatIso {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X)
    (hpi : q ≫ g = pi) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback q ≅ Scheme.Modules.pullback pi :=
  Scheme.Modules.pullbackComp q g ≪≫ Scheme.Modules.pullbackCongr hpi

end DCAG.AlgebraicGeometry.ModuleLimits

end
