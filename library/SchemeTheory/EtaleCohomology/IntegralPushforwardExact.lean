/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/IntegralPushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrim
public import SchemeTheory.EtaleCohomology.Descent.PropertyB
public import Mathlib.CategoryTheory.Sites.EpiMono
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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

/-!
# Direct image along an integral morphism of schemes

Let `f : X ⟶ Y` be an integral morphism of schemes — a finite morphism, for instance. This file
proves [Stacks, Tag 04C2]: direct image along the induced morphism of small étale sites carries
surjections to surjections, both on sheaves of sets and on abelian sheaves; the counit
`f^{-1} f_* F ⟶ F` of the inverse-image/direct-image adjunction is surjective for every abelian
sheaf `F` on `X_étale`; direct image `Ab(X_étale) ⥤ Ab(Y_étale)` is faithful and reflects
injections and surjections; and that functor is exact.

## The shape of the argument

An integral morphism has property (B), by [Stacks, Tag 04DR], and preservation of surjections of
sheaves of sets is the conclusion of [Stacks, Tag 04DO] for a morphism with property (B).

The abelian case is transported from the set-valued one along the forgetful functor: a morphism of
abelian sheaves is epimorphic exactly when it is locally surjective, local surjectivity is a
property of the underlying morphism of sheaves of sets, and the underlying sheaf of sets of a
direct image is the direct image of the underlying sheaf of sets, both being restriction along the
base-change functor `Y_étale ⥤ X_étale`, `V ↦ X ×_Y V`.

Surjectivity of the counit, faithfulness, and reflection of injections and surjections on abelian
sheaves hold for every integral morphism by [Stacks, Tag 04C9].

Exactness is then formal: direct image is a right adjoint, so it preserves finite limits and is
therefore additive; an additive functor between abelian categories which preserves kernels and
epimorphisms preserves homology, hence also finite colimits.

## Main results

All of the following concern an integral morphism of schemes `f : X ⟶ Y`.

* `DCAG.EtaleCohomology.smallEtalePushforward_preservesEpimorphisms_of_isIntegralHom` and
  `DCAG.EtaleCohomology.smallEtalePushforwardAb_preservesEpimorphisms_of_isIntegralHom` —
  direct image carries surjections to surjections, on sheaves of sets and on abelian sheaves.

## Implementation notes

The small étale site of `X : Scheme.{u}` has objects in `Type (u + 1)`, so `Ab.{u + 1}` is the
category of coefficients for which `Ab(X_étale)` is the category of abelian sheaves on it, and
`Type (u + 1)` the corresponding category of coefficients for sheaves of sets. Preservation of
surjections of sheaves of sets needs no sheafification and is stated for an arbitrary `Type v`;
the bundled statement of the tag uses the canonical choice `Type (u + 1)`.

Surjections of sheaves are the epimorphisms and injections the monomorphisms, so the assertions
about surjections and injections are about `Functor.PreservesEpimorphisms`,
`Functor.ReflectsEpimorphisms` and `Functor.ReflectsMonomorphisms`, and exactness of a functor
between abelian categories is preservation of both finite limits and finite colimits.

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
* [Stacks Project, Tag 04C9](https://stacks.math.columbia.edu/tag/04C9)
* [Stacks Project, Tag 04DO](https://stacks.math.columbia.edu/tag/04DO)
* [Stacks Project, Tag 04DR](https://stacks.math.columbia.edu/tag/04DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace DCAG.EtaleCohomology

/-- For an integral morphism of schemes `f : X ⟶ Y`, direct image
`f_{small, *} : Sh(X_étale) ⥤ Sh(Y_étale)` carries surjections of sheaves of sets to surjections.

An integral morphism has property (B) by [Stacks, Tag 04DR], which is the hypothesis of
[Stacks, Tag 04DO]. -/
public theorem smallEtalePushforward_preservesEpimorphisms_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    ((smallEtaleBaseChange f).sheafPushforwardContinuous (Type v) (smallEtaleTopology Y)
      (smallEtaleTopology X)).PreservesEpimorphisms :=
  smallEtalePushforward_preservesEpimorphisms_of_hasPropertyB f (hasPropertyB_of_isIntegralHom f)

end DCAG.EtaleCohomology

end
