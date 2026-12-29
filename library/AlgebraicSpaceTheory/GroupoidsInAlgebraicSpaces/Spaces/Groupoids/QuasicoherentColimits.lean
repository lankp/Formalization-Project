/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCoherator
public import Preliminaries.Tags.StacksAttribute

/-!
# Colimits of quasi-coherent modules on a groupoid in algebraic spaces

Let `(U, R, s, t, c)` be a groupoid in algebraic spaces over an algebraic space `A`.  A colimit
of quasi-coherent modules on it is computed on the underlying `𝒪_U`-modules: the colimit of the
underlying modules carries a unique transition morphism `α : t^*ℱ ⟶ s^*ℱ` compatible with the
transitions of the diagram, that transition satisfies the cocycle and unit conditions, and the
resulting cocone is a colimit.  This is Stacks 077X.

The transport and naturality calculus for the transition morphisms that the construction is
assembled from is supplied here as well.

## Main results

* `AlgebraicGeometry.Space.modulePullback_isLeftAdjoint`: the inverse image of modules along a
  morphism of algebraic spaces is a left adjoint, by the adjunction of Stacks 03LU, and so
  preserves all colimits.

## Implementation notes

The transport of Stacks 0441 is `AlgebraicGeometry.Space.pullbackTransport`, the canonical
identification of `f^*ℱ` with `g^*ℱ` for `f = g`, obtained by transporting at one module.
`AlgebraicGeometry.Space.modulePullbackEqToHom` transports instead at the level of functors, so
that its naturality in the module is an instance of `CategoryTheory.NatTrans.naturality`; the
two agree by `pullbackTransport_eq_modulePullbackEqToHom_app`.

The inverse image `f^*` of Stacks 03LU is a left adjoint, so it preserves colimits; this is
`AlgebraicGeometry.Space.modulePullback_isLeftAdjoint` and it is what makes the transition
morphism on a colimit exist and be unique.  Both the cocycle condition and the unit condition
are then checked leg by leg, using that `(c ≫ t)^*`, respectively `(e ≫ t)^*`, also preserves
the colimit; the two sides of each condition are natural in the module, which is
`AlgebraicGeometry.Space.groupoidPullbackTransition_naturality`,
`AlgebraicGeometry.Space.groupoidTransitionComposite_naturality` and
`AlgebraicGeometry.Space.pullbackTransport_naturality` of Stacks 0441.

The ambient colimits of `𝒪_U`-modules are not constructed here.  The category of sheaves of
modules on the small étale ringed site of an algebraic space is cocomplete at the universe of
the structure rings by Mathlib's `SheafOfModules` colimits together with the sheafification
instances of `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesAbelian.lean`,
and instance search
finds them; this is what makes `colimitTransition` a morphism out of a colimit.

That the colimit of the underlying modules is again quasi-coherent is the arbitrary-colimit
clause of Stacks 03M1 for the space of objects,
`AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentSheaves_schemeUniverse`,
which is what the source proof cites at this point.

The module universe is the universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullback` exists only there; see the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullback.lean`.
The indexing universe of
the colimits is therefore that universe as well.

## References

* [Stacks Project, Tag 077X](https://stacks.math.columbia.edu/tag/077X)
* [Stacks Project, Tag 0441](https://stacks.math.columbia.edu/tag/0441)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u

namespace CategoryTheory

/-- **The composite of two composable morphisms**, as a named operation.

Naming the binary composite keeps it behind an ordinary constant rather than behind the
composition field of the ambient category, exactly as `CategoryTheory.comp₃` does for the triple
composite.  It is needed here for a reason that is invisible at the surface: deciding
`u ≫ v = u' ≫ v'` from `u = u'` forces the kernel to reduce the `CategoryStruct.comp`
projection of the `𝒪`-modules on a small étale ringed site, which opens the two factors
pointwise; when one of them is an `AlgebraicGeometry.Space.pullbackTransport`, reducing it
reaches an `CategoryTheory.eqToHom` over an equality of morphisms of algebraic spaces that is
not definitional, and the kernel exhausts its budget trying to reduce the equality proof.  At
`comp₂` the same comparison is settled argument by argument and costs nothing. -/
def comp₂ {C : Type u₁} [Category.{v₁} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

/-- The binary composite is the composite of its two factors. -/
theorem comp₂_eq {C : Type u₁} [Category.{v₁} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp₂ f g = f ≫ g :=
  rfl

end CategoryTheory

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS}

/-- The inverse image of `𝒪`-modules along a morphism of algebraic spaces is a left adjoint:
its right adjoint is the direct image, by the adjunction of Stacks 03LU.  Consequently it
preserves all colimits. -/
instance modulePullback_isLeftAdjoint {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (modulePullback B S hS f).IsLeftAdjoint :=
  (modulePullbackAdjunction B S hS f).isLeftAdjoint

/-- Transporting along an equality of morphisms is natural in the module, stated at the named
binary composite `CategoryTheory.comp₂`.  This is the form in which the naturality can be used
against a goal whose two sides spell the module differently — through the vertex of a mapped
cocone on one side and through the cocone's own vertex on the other — because the comparison is
then made argument by argument instead of by reducing the composition of the two factors. -/
theorem pullbackTransport_naturality₂ {T X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) {f g : T ⟶ X} (h : f = g) :
    comp₂ (pullbackTransport M h) ((modulePullback B S hS g).map φ) =
      comp₂ ((modulePullback B S hS f).map φ) (pullbackTransport N h) := by
  rw [comp₂_eq, comp₂_eq]
  exact (pullbackTransport_naturality φ h).symm

end AlgebraicGeometry.Space

end
