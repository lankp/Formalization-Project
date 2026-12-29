/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ExtensionByZero/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Extension by zero on the small étale site

Let `j : U ⟶ X` be an étale morphism of schemes.  Composition with `j` carries a scheme étale
over `U` to a scheme étale over `X`, hence defines a functor `U_étale ⥤ X_étale` between the
small étale sites.  This file shows that this functor is a continuous and cocontinuous functor of
sites, and deduces the three functors it induces on abelian sheaves:

* restriction `j^{-1}`, which is literally precomposition: `(j^{-1} G)(V) = G(V)` for `V` étale
  over `U`;
* its right adjoint, the direct image `j_*`;
* its left adjoint, the **extension by zero** `j_!`.

This is Stacks Tag 03S3, parts (1) (sheaves of sets) and (2) (abelian sheaves); the variant for
sheaves of modules over a sheaf of rings, part (3), is not treated here.

## Implementation notes

The small étale site of a scheme `X` is Mathlib's `AlgebraicGeometry.Scheme.Etale`, that is
`CategoryTheory.MorphismProperty.Over @Etale ⊤ X`, with the topology
`AlgebraicGeometry.Scheme.smallEtaleTopology`.  Composition with `j` is
`CategoryTheory.MorphismProperty.Over.map`, which leaves the underlying scheme of an object and
the underlying morphism of a morphism untouched and only changes the structure morphism to `X`.
Since the small étale topology is detected pointwise on underlying spaces
(`DCAG.EtaleCohomology.mem_smallEtaleTopology_iff`), cover preservation and cocontinuity are
immediate from that description; compatible preservation is the argument of Mathlib's
`CategoryTheory.GrothendieckTopology.over_map_compatiblePreserving` for slice categories,
carried out in the étale subcategory, where the auxiliary object needs the extra input that
étale morphisms compose.

Note that composition with `j` is *not* full unless `j` is a monomorphism, so Mathlib's
`CategoryTheory.compatiblePreservingOfDownwardsClosed` does not apply, and it is not
representably flat (the comma categories are empty over objects admitting no map to `U`), so
`CategoryTheory.compatiblePreservingOfFlat` does not apply either.

`j_!` is realised through `CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback`, that
is as the sheafification of the left Kan extension along composition with `j`.  The explicit
description of that left Kan extension as the presheaf `V ↦ ⨁_{V → U} F(V → U)` of Stacks Tag
0F4K is *not* proved here; everything in this file uses only the universal property.

The repository already has an inverse image on abelian sheaves of small étale sites for an
arbitrary morphism of schemes, `DCAG.EtaleCohomology.etaleAbelianInverseImage`, built as the
sheafified left Kan extension along *base change*.  For an étale `j` that functor and
`DCAG.EtaleCohomology.etaleRestriction` are both reasonable readings of `j^{-1}`; identifying
them is a Beck–Chevalley statement that is not proved here.

## References

* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 03S4](https://stacks.math.columbia.edu/tag/03S4)
* [Stacks Project, Tag 0F4K](https://stacks.math.columbia.edu/tag/0F4K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace AlgebraicGeometry.Etale

/-- Being étale is stable under composition, as a statement about the morphism property
`@AlgebraicGeometry.Etale` rather than about individual morphisms.  Mathlib has this bundled
only inside `AlgebraicGeometry.Etale.instIsMultiplicativeScheme`, from which typeclass
inference does not extract it. -/
@[sga "1 I 4.6"]
theorem isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
  Etale.instIsMultiplicativeScheme.toIsStableUnderComposition

end AlgebraicGeometry.Etale

attribute [local instance] AlgebraicGeometry.Etale.isStableUnderComposition
attribute [local instance] AlgebraicGeometry.Etale.instIsMultiplicativeScheme

end
