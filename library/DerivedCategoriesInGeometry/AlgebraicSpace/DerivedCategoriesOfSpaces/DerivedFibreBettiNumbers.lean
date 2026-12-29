/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedFibreBettiNumbers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackPseudofunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.BottomRankStratum
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite

/-!
# The derived-fibre Betti numbers and Euler characteristic on an algebraic space

Let `Y` be an algebraic space over a scheme `S` and `K` an object of `D(𝒪_Y)`.  A point of `Y`
is represented by a field-valued point `p : Spec(k) ⟶ Y`.  The *derived fibre* of `K` at `p` is
the derived pullback `Lp^*K`, an object of the derived category of modules on the small étale
site of `Spec(k)`; its `n`-th cohomology sheaf is a module on that site, and its sections over
`Spec(k)` itself form a `k`-vector space.  The `n`-th derived-fibre Betti number of `K` at `p` is
the dimension of that vector space, and the derived-fibre Euler characteristic is the alternating
sum of the Betti numbers.  This is the function of Stacks 0D1Y and of Stacks 0D1Z, read through
the description of the points of `Y` of Stacks 03BU.

## Main definitions

* `AlgebraicGeometry.Space.FieldValuedPoint.toSpace`: the morphism `Spec(k) ⟶ Y` of algebraic
  spaces of a field-valued point.

## Implementation notes

A point of `Y` is an equivalence class of field-valued points, and the two functions on `|Y|`
are evaluated at the representative `Quot.out x` of the class.  For a `K` with quasi-coherent
cohomology, in particular a perfect `K`, the value does not depend on the representative, because
a field extension `k ⊆ k'` is flat and the dimension of a vector space does not change under
extension of scalars; that independence is not used to define the functions, and it is the
theorem `AlgebraicGeometry.Space.derivedFibreBettiAt_eq_of_class_eq`.

The Euler characteristic is a `finsum` over all of `ℤ`, which is `0` unless finitely many Betti
numbers are nonzero.  This is the convention of
`AlgebraicGeometry.DerivedFibreBetti.chiDerivedFibre` for schemes, with the same signs
`Int.negOnePow`; for a perfect `K` only finitely many Betti numbers are nonzero.

The derived pullback is `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`, whose existence
premise is supplied by
`AlgebraicGeometry.Space.hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy`.  The
sections over `Spec(k)` are the sections over the identity chart
`AlgebraicGeometry.Space.idChart`, the terminal object of the small étale site of `Spec(k)`, so
they are the global sections of the cohomology sheaf.

## References

* [Stacks Project, Tag 0D1Y](https://stacks.math.columbia.edu/tag/0D1Y)
* [Stacks Project, Tag 0D1Z](https://stacks.math.columbia.edu/tag/0D1Z)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
/- The standard model of the derived category is forced by
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`. -/
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace FieldValuedPoint

variable {Y : AlgebraicSpaces B S hS}

/-- The morphism `Spec(k) ⟶ Y` of algebraic spaces corresponding to a field-valued point of `Y`,
by the Yoneda lemma. -/
def toSpace (p : FieldValuedPoint B S hS Y.1) : schemeSpace p.siteObject ⟶ Y :=
  ObjectProperty.homMk (yonedaEquiv.symm p.value)

end FieldValuedPoint

variable (Y : AlgebraicSpaces B S hS)

/-- The morphism of a field-valued point of `Y'` followed by `g : Y' ⟶ Y` is the morphism of the
image field-valued point of `Y`. -/
theorem FieldValuedPoint.toSpace_map {Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (p : FieldValuedPoint B S hS Y'.1) :
    (p.map B S hS Y'.1 g.hom).toSpace = p.toSpace ≫ g := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm (g.hom.app _ p.value) = yonedaEquiv.symm p.value ≫ g.hom
  rw [yonedaEquiv_symm_naturality_right]

end AlgebraicGeometry.Space

end
