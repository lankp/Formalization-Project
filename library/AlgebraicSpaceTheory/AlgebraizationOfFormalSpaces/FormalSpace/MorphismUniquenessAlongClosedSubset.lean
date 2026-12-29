/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/MorphismUniquenessAlongClosedSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ShrinkYoneda
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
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
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CounterexampleCodimension
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Artinian.Ring
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Basic
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Unramified.Locus
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.DiagonalProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability

/-!
# Two morphisms agreeing away from a closed subset and on its formal completion

Let `S` be a scheme contained in a big fppf site `B`, let `X` and `Y` be locally Noetherian
algebraic spaces over `S`, let `T ⊆ |X|` and `T' ⊆ |Y|` be closed subsets, and let
`a, b : X ⟶ Y` be morphisms with `|a| (T) ⊆ T'` and `|b| (T) ⊆ T'`. If `a` and `b` agree on the
open subspace `X ∖ T` and the induced morphisms of completions
`a_{/T}, b_{/T} : X_{/T} ⟶ Y_{/T'}` agree, then `a = b`.

The two conditions do *not* cover `X`: a section of `X` over an object of the site need lie
neither over `T` nor over its complement. What makes the statement true is that the locus where
`a` and `b` agree is an *étale* subspace of `X`: it is cut out by the diagonal of `Y`, hence is
a monomorphism locally of finite type over `X`, and the completion hypothesis makes its base
change to every infinitesimal neighbourhood of `T` an isomorphism, which forces étaleness over
`T` by the infinitesimal lifting criterion.

## Main definitions

* `AlgebraicGeometry.Space.completionSubfunctorMap` is the morphism of completions
  `X_{/T} ⟶ Y_{/T'}` induced by a morphism `X ⟶ Y` carrying `T` into `T'`.

## Implementation notes

*The completion.* `X_{/T}` is the completion of Stacks 0AIZ, the subfunctor
`AlgebraicGeometry.Space.completionSubfunctor` of sections whose point-set image lies in `T`;
`AlgebraicGeometry.Space.completionSheaf` is its fppf sheafification, to which it is
canonically isomorphic because the condition on a section is already fppf-local. The hypothesis
is therefore stated for the induced morphism of subfunctors. Likewise `X ∖ T` is
`AlgebraicGeometry.Space.openSubspaceOfPoints` applied to `Tᶜ`, the open subspace of Stacks
03BZ with point set `Tᶜ`, and the hypothesis is the equality of the two restrictions along its
inclusion.

*The argument.* Equality of morphisms out of `X` may be tested on a surjective étale atlas
`p : V ⟶ X` (`AlgebraicGeometry.Space.hom_ext_of_etale_atlas`), and the atlas may be chosen
with `V` locally Noetherian since `X` is. Write `W ⊆ |V|` for the inverse image of `T`, a closed
subset, and let `E = V ×_{(p a, p b), Y × Y} Y` be the locus in `V` where the two composites
agree. The diagonal of `Y` is representable, a monomorphism and locally of finite type — Stacks
02X4 — so `E` is an object of the site and `E ⟶ V` is a monomorphism of schemes locally of
finite type. A morphism `Z ⟶ V` factors through `E` exactly when the two composites to `Y` agree
on it, so:

* the open complement of `W` factors through `E`, because its image in `|X|` misses `T`, by the
  hypothesis on `X ∖ T`;
* every infinitesimal neighbourhood of the reduced closed subscheme supported on `W` factors
  through `E`, because such a neighbourhood has underlying space `W` and so its image in `|X|`
  lies in `T`, by the hypothesis on the completions.

A monomorphism with a section is an isomorphism, so the base change of `E ⟶ V` to each of those
is an isomorphism, hence étale; **Stacks 0A43** then makes `E ⟶ V` étale at every point over
`W`, and over the open complement it is an isomorphism. An étale monomorphism is an open
immersion, and the same two factorizations make it surjective, so `E ⟶ V` is an isomorphism and
the two composites agree.

*What the Noetherian hypothesis is for.* Only local Noetherianness of `X` is used, through
Stacks 0A43. The source assumes it of `Y` as well; that hypothesis is recorded and unused.

## References

* [Stacks Project, Tag 0AR7](https://stacks.math.columbia.edu/tag/0AR7)
* [Stacks Project, Tag 0GI1](https://stacks.math.columbia.edu/tag/0GI1)
* [Stacks Project, Tag 0A43](https://stacks.math.columbia.edu/tag/0A43)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Thickenings

universe u

namespace AlgebraicGeometry

/-! ### Monomorphisms of schemes with sections along a closed subset -/

namespace Space

/-! ### The completion of a morphism along a closed subset -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- The morphism determined by the image of a section under a morphism of presheaves. -/
private theorem yonedaEquiv_symm_app {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : X ⟶ Y)
    (W : BigFppfOver B S hS) (x : X.obj (op W)) :
    yonedaEquiv.symm (a.app (op W) x) = yonedaEquiv.symm x ≫ a := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

end Space

end AlgebraicGeometry

end
