/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LiftDifferenceDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The descent of the difference of two lifts to a map out of the differentials

Let `a : X ⟶ Y` and `b : Y ⟶ T` be morphisms of algebraic spaces over a scheme `S` and let `C`
be a sheaf of `𝒪_X`-modules.  [Stacks Project, Tag 0618] produces, out of two lifts of one
morphism across a square-zero thickening, a `T`-derivation of `𝒪_Y` with values in `a_*C`, and
Equation [Stacks Project, Tag 0619] turns that derivation into an `𝒪_X`-linear map

`θ : a^*Ω_{Y/T} ⟶ C`.

The difference of the two lifts is, to begin with, a derivation not of `𝒪_Y` but of the
structure sheaf `A` of the *thickening* of `Y`, which surjects onto `𝒪_Y` only locally: the map
`A ⟶ 𝒪_Y` of a thickening is an epimorphism of sheaves and is not surjective on the sections
over an object of the site, the obstruction being `H¹` of the defining ideal there.  So the
passage from the difference to a derivation of `𝒪_Y` — the **descent** — is not sectionwise.
This file proves it, and composes it with Equation (0619) to produce `θ`.

The descent is proved in the abelian category of sheaves of abelian groups rather than by a
gluing argument: the quotient map is an epimorphism there, the derivation kills its kernel, and
an epimorphism in an abelian category is the cokernel of its kernel.  The only place where the
sheaf condition is used by hand is the Leibniz rule for the descended family, which is an
equation between two sections that agree on the covering sieve where the two arguments lift.

## Main results

* `AlgebraicGeometry.Space.additive_modulePushforward` and
  `AlgebraicGeometry.Space.additive_modulePullback`: the two module functors of Stacks 03LU are
  additive, which is what makes the transposition of Equation (0619) additive and hence the
  differences add.

## Implementation notes

**Why the descent is an abelian-category factorization and not a gluing argument.**  A
derivation `D : A ⟶ F` killing `ker q` factors through `q` as soon as `q` is an epimorphism and
`ker q` is a kernel of it, which in an abelian category is automatic
(`CategoryTheory.Abelian.epiDesc`).  Sheaves of abelian groups on the small étale site of an
algebraic space form an abelian category — sheafification exists there, by
`AlgebraicGeometry.Space.SmallEtale.instHasSheafify` — and a locally surjective morphism of
sheaves of rings is an epimorphism of the underlying sheaves of abelian groups, since the two
morphisms have the same components and therefore the same image sieves.  So no covering family
has to be chosen and no section has to be glued.  The alternative, defining the descended
derivation on a cover and gluing, needs the surjectivity of `A(V) ⟶ 𝒪_Y(V)` on affine objects
and a compatibility check on overlaps; it is not used.

**Where the sheaf condition is still used.**  In the Leibniz rule
`DCAG.Sites.QuotientDerivation.descend_mul`.  The descended family is only known to compute
the given derivation on the sections in the image of `q`, so for two arbitrary sections `x, y`
of `𝒪_Y` both sides of the rule are compared after restriction to the intersection of the two
image sieves, where `x` and `y` lift; the target being a sheaf, hence separated, the two
sections are then equal.  `CategoryTheory.Presheaf.localPreimage` provides the lifts.

**Why the values of the difference are given as a square-zero ideal with an injection.**  The
difference of the two lifts is a section of the ambient sheaf of rings `𝒜` and the module `C`
of values has to be identified with the ideal it lands in.  That identification is the datum
`DCAG.Sites.SquareZeroValues`: an additive injection `ι : M ⟶ 𝒜` compatible with restriction
whose image has square zero, together with the commutativity of the sections of `𝒜`.  The
commutativity is a field because the ambient object is a `Sheaf J RingCat` — the structure
sheaves of this development are indexed over `RingCat`, not `CommRingCat`, which is why the
same hypothesis appears as `AlgebraicGeometry.Space.ringSheaf_mul_comm_smallEtaleRingedSite`
elsewhere in the library.  It is used in exactly one place, the Leibniz rule
`DCAG.Sites.LiftDifferenceData.diff_mul`, through the ring identity
`a * b - c * d = a * (b - d) + b * (a - c)` which holds when `(a - c) * (b - d) = 0`.

**Why the `𝒪`-action on the module is a field and not a conclusion.**  The ideal of values is
an `𝒜`-module, and the action factors through the reduction of `𝒜` because the ideal has square
zero; what the descent needs is the action of `𝒪_Y`, and that is the action through `f`.  The
field `ι_smul` records exactly this, on the sections in the image of `q`, which is what the
Leibniz rule consumes.  Producing the `𝒪_Y`-action from the `𝒜`-action would itself be a
descent, of a bilinear map, and is not needed: in the geometric situation the module is
`a_*C` and is an `𝒪_Y`-module to begin with.

**What is taken as given and what is proved.**  The two lifts are an arbitrary pair of
morphisms of sheaves of rings into one ambient sheaf of rings on the small étale site of `Y`.
Identifying the two comorphisms of two morphisms of thickenings as a pair of maps with one and
the same target is the structure-sheaf half of [Stacks Project, Tag 05ZM]; that identification
is available unconditionally in
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferenceCommonTarget.lean` and in
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/BaseChangeOfEqualRestriction.lean`, and the
square-zero ideal of values at an arbitrary target space is
`AlgebraicGeometry.Space.squareZeroValuesAt`.  What is proved here is the descent,
unconditionally and for an arbitrary pair of maps.  The remaining step of [Stacks Project, Tag
0618] — matching hypothesis (2) of the source, the equality of the two maps of conormal modules
of [Stacks Project, Tag 04CP], against the agreement of the two maps on the defining ideal which
the data below take as a field — is
`AlgebraicGeometry.Space.restrictedSharpThroughThickening_app_eq_of_conormalMap_eq`, and the
statement of that tag is
`AlgebraicGeometry.Space.exists_derivation_restrictedSharpThroughThickening_sub`.

## References

* [Stacks Project, Tag 0618](https://stacks.math.columbia.edu/tag/0618)
* [Stacks Project, Tag 0619](https://stacks.math.columbia.edu/tag/0619), the transposition of a
  derivation into a map out of the differentials.
* [Stacks Project, Tag 04CT](https://stacks.math.columbia.edu/tag/04CT), the sheaf of
  differentials and its universal derivation.
* [Stacks Project, Tag 0CKE](https://stacks.math.columbia.edu/tag/0CKE), the equation this
  descent is the main input of.
* [Stacks Project, Tag 05ZM](https://stacks.math.columbia.edu/tag/05ZM), the identification
  which is still taken as given.
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU), the two module
  functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v₁ u₁

/-! ### The descended derivation of an algebraic space, and the map on differentials -/

namespace AlgebraicGeometry.Space

open DCAG.Sites

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {Y T : AlgebraicSpaces B S hS} (b : Y ⟶ T)
  {A : Sheaf (SmallEtale.topology B S hS Y.1) RingCat.{u}}
  {q : A ⟶ structureRingSheaf B S hS Y} [Sheaf.IsLocallySurjective q]
  {M : Modules B S hS Y.1 Y.2}



section Differentials

variable {X : AlgebraicSpaces B S hS} (a : X ⟶ Y) (C : Modules B S hS X.1 X.2)
/-- **The direct image of modules along a morphism of algebraic spaces is additive.**  It is a
right adjoint, hence preserves binary products and the zero morphisms. -/
instance additive_modulePushforward : (modulePushforward B S hS a).Additive :=
  haveI : (modulePushforward B S hS a).IsRightAdjoint :=
    ⟨_, ⟨modulePullbackAdjunction B S hS a⟩⟩
  Functor.additive_of_preserves_binary_products _

/-- **The inverse image of modules along a morphism of algebraic spaces is additive**, being the
left adjoint of an additive functor. -/
instance additive_modulePullback : (modulePullback B S hS a).Additive :=
  Adjunction.left_adjoint_additive (modulePullbackAdjunction B S hS a)

end Differentials

end AlgebraicGeometry.Space

end
