/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/ModificationCompletionDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.LocalProperties.Noetherian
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
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.FormalSpace.MorphismUniquenessAlongClosedSubset
import all AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.FormalSpace.MorphismUniquenessAlongClosedSubset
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
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage

/-!
# The existence half of Stacks 0GI3 is étale local

Let `X` be a locally Noetherian algebraic space over `S`, let `T ⊆ |X|` be closed with open
complement `U`, let `f : X' ⟶ X` be a morphism whose base change `f⁻¹(U) ⟶ U` is an
isomorphism, and let `W` be an algebraic space. Fix a morphism `w' : X' ⟶ W` and a morphism
`ŵ : X_{/T} ⟶ W` which are compatible on `X'_{/T}`. A *solution* over a morphism
`q : V ⟶ X` is a morphism `w_V : V ⟶ W` restricting to the base change of `w'` on
`X' ×_X V` and to the base change of `ŵ` on `V_{/q⁻¹T}`; a solution over `𝟙 X` is a morphism
`w : X ⟶ W` whose image under the comparison map of Stacks 0GI3 is `(w', ŵ)`. This file shows
that a solution over `X` exists as soon as solutions exist étale locally over the points of `T`
of an atlas: solutions are unique (Stacks 0GI1), restrict along morphisms, exist over every
étale chart contained in `U`, and glue.

## Implementation notes

Over a site object `V` étale over `X` two solutions agree by the uniqueness statement of Stacks
0GI1, which is the private lemma
`AlgebraicGeometry.Space.eq_of_eq_on_compl_of_eq_on_completion` of the file containing the
injectivity half of Stacks 0GI3: on `V ∖ q⁻¹T` both solutions are the composite of the inverse of
`f⁻¹(U) ⟶ U` with `w'`, and on `V_{/q⁻¹T}` both are the base change of `ŵ`. Over `U` the same
composite is a solution, the compatibility of `(w', ŵ)` providing the condition on completions.
The local solutions over the members of an étale covering of an atlas `V` glue, because `W` is a
sheaf and they agree on the fibre products of the members, to a morphism `V ⟶ W` which is again
a solution (being a solution is checked on a covering sieve), and that morphism descends to `X`
along the atlas (`AlgebraicGeometry.Space.existsUnique_hom_of_atlas_invariant`), the two
restrictions to the kernel pair being solutions over the same morphism. Finally a solution over
the atlas is a solution over `X`: the comparison with `w'` is checked on an atlas of the base
change `X' ×_X V`, and the comparison with `ŵ` on sections, after the surjective étale base
change of the atlas.

## References

* [Stacks Project, Tag 0GI3](https://stacks.math.columbia.edu/tag/0GI3)
* [Stacks Project, Tag 0GI1](https://stacks.math.columbia.edu/tag/0GI1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-! ### Solutions over the open complement -/

/-- The range of the points of the section `q(y)` is the image of the range of the points of
`y`. -/
theorem range_pointsMap_yonedaEquiv_symm_app {G X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (q : G ⟶ X) (Zo : BigFppfOver B S hS) (y : G.obj (op Zo)) :
    Set.range (pointsMap B S hS (yoneda.obj Zo) (yonedaEquiv.symm (q.app (op Zo) y))) =
      pointsMap B S hS G q ''
        Set.range (pointsMap B S hS (yoneda.obj Zo) (yonedaEquiv.symm y)) := by
  rw [yonedaEquiv_symm_app, pointsMap_comp, Set.range_comp]

/-! ### Gluing local solutions -/

/-- A morphism all of whose points lie in `T'` factors through the subfunctor cut out by
`T'`. -/
theorem range_le_openSubspaceOfPoints_of_range_subset {G X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (q : G ⟶ X) (T' : Set (points B S hS X)) (h : Set.range (pointsMap B S hS G q) ⊆ T') :
    Subfunctor.range q ≤ openSubspaceOfPoints B S hS X T' := by
  rintro Zo _ ⟨y, rfl⟩
  rw [mem_openSubspaceOfPoints_iff]
  change Set.range (pointsMap B S hS (yoneda.obj Zo.unop)
    (yonedaEquiv.symm (q.app (op Zo.unop) y))) ⊆ T'
  rw [range_pointsMap_yonedaEquiv_symm_app]
  rintro _ ⟨x, -, rfl⟩
  exact h ⟨x, rfl⟩

end Space

end AlgebraicGeometry

end
