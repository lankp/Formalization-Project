/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PolarizedFamiliesForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Widesubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurveFamilies
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.Descent.EtaleLocal.Characterization
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable

/-!
# Forgetting the polarization of a proper flat family (Stacks 0D3Y)

A polarized family `(X ⟶ S, ℒ)` of Stacks 0D1M is a proper, flat morphism of schemes of finite
presentation together with a relatively ample invertible module on its source. Forgetting the
module leaves a proper, flat morphism of finite presentation, and reading its source and target
as algebraic spaces over the terminal scheme presents it as an object of the category
`AlgebraicGeometry.CartesianProperFlatSpaces` of Stacks 0D1E. A morphism of polarized families is
a cartesian square, so it is carried to a strongly cartesian morphism of that category, and the
construction is the forgetful functor of Stacks 0D3Y.

The base of a polarized family is an arbitrary scheme of the site, so the ambient base of the
target category has to be a terminal scheme; `AlgebraicGeometry.integerBase` is the one the
chapter uses, and `AlgebraicGeometry.BigFppfSite.contains_integerBase` shows that every big fppf
site contains it, so no size hypothesis beyond the site itself is needed.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_integerBase`: every big fppf site contains the terminal
  scheme, so the absolute case of a category over the site needs no extra hypothesis.
* `AlgebraicGeometry.Space.isQuasiCompact_yoneda_map`: the represented reading of Stacks 03HD,
  one of the ways a property of a morphism of schemes of the site transfers to the morphism of
  algebraic spaces it represents. The étale-chart way, through Stacks 04R1, is
  `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map`, proved in
  `AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation`. The third way
  used below,
  the represented reading of Stacks 03XD, is
  `AlgebraicGeometry.Space.universallyClosed_yoneda_map`, which is proved alongside Stacks 03XD
  itself in `AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable`.

## Implementation notes

The three predicates of `AlgebraicGeometry.isProperFlatSpace` are built differently, so the image
of a polarized family is shown to satisfy them by three different routes. Flatness, being locally
of finite presentation and being locally of finite type are chart conditions in the sense of
Stacks 03MJ, so they come from `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map` applied
to the three instances of Stacks 04R3. Quasi-compactness and universal closedness are conditions
on all base changes, so they come from the represented readings of Stacks 03HD and 03XD.
Separatedness and quasi-separatedness are conditions on the relative diagonal, and for a
represented morphism they are the corresponding conditions on the morphism of schemes by
Stacks 03KY.

In particular quasi-compactness of the represented morphism is obtained from quasi-compactness of
the morphism of schemes, which a morphism of finite presentation has by definition, rather than
from universal closedness of the morphism of algebraic spaces. Stacks 04XW — that a universally
closed morphism of algebraic spaces is quasi-compact — is therefore not needed here.

Morphisms are carried by `AlgebraicGeometry.spacesProjection_isStronglyCartesian_iff` of
Stacks 04U9: a cartesian square of schemes of the site stays cartesian after Yoneda, and the
comparison morphism into the fibre product of algebraic spaces is then an isomorphism, which is
exactly the condition defining the morphisms of `CartesianProperFlatSpaces`.

Both the object and the morphism assignment are given in term mode, with their proof obligations
split off as named results. The functor laws are equalities of morphisms of a wide subcategory of
a full subcategory of a comma category, and are proved by projecting to the underlying morphisms
of the site, which only reduce when the assignments are not built by tactic.

## References

* [Stacks Project, Tag 0D3Y](https://stacks.math.columbia.edu/tag/0D3Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### The terminal scheme as an ambient base -/

/-- Every big fppf site contains the terminal scheme `Spec (ULift ℤ)`: its size is `ℵ₀`, which is
below the cutoff of any big fppf site. -/
theorem BigFppfSite.contains_integerBase (B : BigFppfSite.{u}) : B.Contains integerBase.{u} := by
  change integerBase.{u}.size < B.cutoff
  simpa [integerBase, Scheme.size_Spec] using B.aleph0_lt_cutoff

/-! ### Transferring a property of schemes to the algebraic space it represents -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact morphism of schemes of the site represents a quasi-compact morphism of
algebraic spaces in the sense of Stacks 03HE.

This is the direction of `AlgebraicGeometry.Space.isQuasiCompact_of_presheaf_quasiCompact` that
needs no representability hypothesis beyond the one Yoneda supplies. -/
theorem isQuasiCompact_yoneda_map {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : QuasiCompact ((BigFppfOver.toScheme B S hS).map f)) :
    IsQuasiCompact B S hS (yoneda.map f) := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have : (MorphismProperty.inverseImage (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    ⟨fun hs hg => MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @QuasiCompact) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS (MorphismProperty.relative_map hf)

end Space

end AlgebraicGeometry

end
