/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/TwoFibreProductAlgebraicStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A 2-fibre product over a stack with representable diagonal is algebraic (Stacks 04TF)

Let `B` be a big fppf site, `S` a scheme contained in it, and let `𝒵` be a stack in groupoids
over the big fppf site of `S` whose diagonal is representable by algebraic spaces. If `𝒳` and
`𝒴` are algebraic stacks over `S` and `f : 𝒳 ⟶ 𝒵`, `g : 𝒴 ⟶ 𝒵` are 1-morphisms of stacks in
groupoids, then the 2-fibre product `𝒳 ×_{f, 𝒵, g} 𝒴` is an algebraic stack over `S`.

The three clauses of `AlgebraicGeometry.Stack.IsAlgebraicStack` are checked in turn, following
the source.

* The stack condition is Stacks 02ZL. The library's `@[stacks 02ZL]`
  `CategoryTheory.TwoFibreProductOver.isStack_isFiberedInGroupoids_structureFunctor` proves it
  in the sieve-indexed rendering `CategoryTheory.Functor.IsStack` of Stacks 026F, while
  `AlgebraicGeometry.Stack.IsAlgebraicStack` asks for the family-indexed
  `CategoryTheory.Functor.IsStackInGroupoids` of Stacks 02ZI, and the bridge from the one to the
  other runs the wrong way. So the two conditions of the family-indexed form are proved here
  directly from those of the factors: the isomorphism-sheaf condition from the morphism-presheaf
  sheaf condition of the 2-fibre product, and effective descent by descending the two components
  of a descent datum separately and gluing their comparison isomorphisms.
* The diagonal condition is condition (2) of Stacks 045G for the 2-fibre product: the source's
  cartesian square of `Isom`-sheaves is the pullback description of the morphism presheaf of the
  2-fibre product, and the three corners are algebraic spaces by condition (2) for `𝒳`, `𝒴` and
  `𝒵`, so the pullback is one by Stacks 02X2.
* The presentation is the composite of base changes of presentations of `𝒳` and of `𝒴`, as in
  the source. The resulting 1-morphism has an algebraic space as source rather than a scheme,
  and the final step of the source — "choosing a scheme `W` and a surjective étale morphism
  `W → F`" — is
  `AlgebraicGeometry.Stack.exists_schemePresentation_of_isRepresentableByAlgebraicSpace`.

## Implementation notes

The source's last step is isolated as
`exists_schemePresentation_of_isRepresentableByAlgebraicSpace` because it is the only place a
presentation by an algebraic space has to be replaced by a presentation by a scheme. Its proof
composes a scheme atlas of the representing algebraic space — which exists because the stack of
an algebraic space is an algebraic stack, `AlgebraicGeometry.Stack.isAlgebraicStack_fibredCategory`
— with the given 1-morphism, by Stacks 0301 for representability and Stacks 045B for the
surjectivity and smoothness. Transporting the given 1-morphism from its source to the category of
elements of the representing algebraic space is the cheap half of Stacks 0457, i.e.
`AlgebraicGeometry.Stack.nonempty_equivalenceOver_fst_of_equivalence_source`, for which
`relativeProperty_of_forall_nonempty_equivalenceOver_fst` is the relative-property companion of
`AlgebraicGeometry.Stack.isRepresentableByAlgebraicSpaces_of_forall_nonempty_equivalenceOver_fst`.

This is deliberately *not* Stacks 05UL, whose conclusion is the same presentation clause from the
same hypotheses: 05UL also proves the diagonal clause, and that is the part which needs
Bootstrap 04S6. Here the diagonal clause is already available for the 2-fibre product, so only
the presentation clause is needed and no bootstrap is involved.

The canonical 2-fibre product square and its universal property are
`CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare` and
`CategoryTheory.CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare`, so the base changes
of the two presentations are instances of Stacks 0302 and Stacks 045C. The fppf
`CategoryTheory.MorphismProperty.IsLocalAtTarget` instances that Stacks 045B and Stacks 045C ask
for are the existing `@[stacks 0429 "the fppf precoverage"]` and
`@[stacks 041Q "the fppf precoverage"]`, so no comparison of the fppf and fpqc precoverages is
made here.

## References

* [Stacks Project, Tag 02ZL](https://stacks.math.columbia.edu/tag/02ZL)
* [Stacks Project, Tag 0300](https://stacks.math.columbia.edu/tag/0300)
* [Stacks Project, Tag 0301](https://stacks.math.columbia.edu/tag/0301)
* [Stacks Project, Tag 026O](https://stacks.math.columbia.edu/tag/026O)
* [Stacks Project, Tag 045B](https://stacks.math.columbia.edu/tag/045B)
* [Stacks Project, Tag 045C](https://stacks.math.columbia.edu/tag/045C)
* [Stacks Project, Tag 045G](https://stacks.math.columbia.edu/tag/045G)
* [Stacks Project, Tag 04TF](https://stacks.math.columbia.edu/tag/04TF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Stack

-- The objects and morphisms of `CategoryTheory.TwoFibreProductOver` are spelled through
-- `CategoryTheory.Functor.pullbackFiber`, `CategoryTheory.Functor.Fiber.fiberInclusion` and
-- `CategoryTheory.Functor.fiberFunctorOfCompEq`, so the instance arguments of
-- `CategoryTheory.Functor.IsHomLift` and `CategoryTheory.Functor.IsCartesian` are only found
-- after unfolding those. Each section therefore makes exactly the constructions its own
-- declarations are phrased in locally `implicit_reducible`, as
-- `StacksFrontier.CategoryTheory.Sites.Stack.IsomPresheafVertHom` does for the same reason.

universe u w v₁ w₁

section ProductDescent
universe uC uX uY uZ vC vX vY vZ t
variable {C : Type uC} [Category.{vC} C] {X : Type uX} [Category.{vX} X]
  {Y : Type uY} [Category.{vY} Y] {Z : Type uZ} [Category.{vZ} Z]
variable (pX : X ⥤ C) (pY : Y ⥤ C) (pZ : Z ⥤ C)
  (F : X ⥤ Z) (G : Y ⥤ Z) (hF : F ⋙ pZ = pX) (hG : G ⋙ pZ = pY)
  (J : GrothendieckTopology C)
local notation "pP" => TwoFibreProductOver.structureFunctor pX pY pZ F G
local notation "πX" => TwoFibreProductOver.fst pX pY pZ F G
local notation "πY" => TwoFibreProductOver.snd pX pY pZ F G
end ProductDescent

section ProductIsom
universe uC uX uY uZ vC vX vY vZ t
variable {C : Type uC} [Category.{vC} C] {X : Type uX} [Category.{vX} X]
  {Y : Type uY} [Category.{vY} Y] {Z : Type uZ} [Category.{vZ} Z]
variable (pX : X ⥤ C) (pY : Y ⥤ C) (pZ : Z ⥤ C)
  (F : X ⥤ Z) (G : Y ⥤ Z) (hF : F ⋙ pZ = pX) (hG : G ⋙ pZ = pY)
  (J : GrothendieckTopology C)
local notation "pP" => TwoFibreProductOver.structureFunctor pX pY pZ F G
local notation "πX" => TwoFibreProductOver.fst pX pY pZ F G
local notation "πY" => TwoFibreProductOver.snd pX pY pZ F G

end ProductIsom

attribute [local implicit_reducible] Bicategory.InducedBicategory
  BasedFunctor.comp Bicategory.InducedBicategory.categoryStruct
  Bicategory.InducedBicategory.bicategory BasedCategory.bicategory
attribute [local simp] Bicategory.InducedBicategory.bicategory_comp_hom

attribute [local implicit_reducible] TwoFibreProductOver.fst TwoFibreProductOver.snd
  TwoFibreProductOver.structureFunctor

section AtlasComparison
universe uC vC uX vX uY vY uZ vZ uU vU uV vV
variable {C : Type uC} [Category.{vC} C]
  {X : Type uX} [Category.{vX} X] {Y : Type uY} [Category.{vY} Y]
  {Z : Type uZ} [Category.{vZ} Z] {U : Type uU} [Category.{vU} U]
  {V : Type uV} [Category.{vV} V]
  (pX : X ⥤ C) (pY : Y ⥤ C) (pZ : Z ⥤ C) (pU : U ⥤ C) (pV : V ⥤ C)
  (f : X ⥤ Z) (g : Y ⥤ Z) (a : U ⥤ X) (b : V ⥤ Y)
  (hf : f ⋙ pZ = pX) (hg : g ⋙ pZ = pY)
  (ha : a ⋙ pX = pU) (hb : b ⋙ pY = pV)
local notation "pP" => TwoFibreProductOver.structureFunctor pX pY pZ f g
local notation "πX" => TwoFibreProductOver.fst pX pY pZ f g
local notation "πY" => TwoFibreProductOver.snd pX pY pZ f g
local notation "pA" => TwoFibreProductOver.structureFunctor pP pU pX πX a
local notation "πP" => TwoFibreProductOver.fst pP pU pX πX a
local notation "R" => TwoFibreProductOver pA pV pY (πP ⋙ πY) b
local notation "Q" => TwoFibreProductOver pU pV pZ (a ⋙ f) (b ⋙ g)

end AtlasComparison

end AlgebraicGeometry.Stack

end
