/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/SeparatedAndClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.DiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence

/-!
# Separatedness and universal closedness across a morphism of thickenings of algebraic spaces

A morphism of thickenings of algebraic spaces over a scheme `S` is a commutative square

```
X --a--→ Y
|        |
i        j
↓        ↓
X' --b-→ Y'
```

whose vertical arrows are the inclusions of thickenings, that is a morphism in the arrow
category whose source and target arrows are the inclusions `G.ι` and `H.ι` of closed
subspaces that are surjective on points. Then `a` is universally closed, quasi-compact,
respectively separated exactly when `b` is. More generally this holds for any commutative square
whose vertical arrows are closed immersions, the left one surjective.

## References

* [Stacks Project, Tag 09ZY](https://stacks.math.columbia.edu/tag/09ZY)
* [Stacks Project, Tag 05W8](https://stacks.math.columbia.edu/tag/05W8)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Thickenings

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- `inferInstance` for `HasPullbacks` on presheaves over the big fppf site is a deep instance search
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_SeparatedAndClosed :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Shortcut for pullbacks of presheaves on the big fppf site over `S`. -/
local instance (priority := high) hasPullback_presheaf_SeparatedAndClosed
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The relative diagonal -/

section Diagonal

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The relative diagonal of a morphism of algebraic spaces over `S` is locally of finite
type. -/
theorem isLocallyOfFiniteType_pullback_diagonal (hX : IsAlgebraicSpace B S hS X) (q : X ⟶ Y) :
    IsLocallyOfFiniteType B S hS (pullback.diagonal q) :=
  presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType B S hS (pullback.diagonal q)
    (presheaf_of_isPullback B S hS (isPullback_pullbackDiagonal_diag B S hS q)
      (presheaf_locallyOfFiniteType_diag B S hS X hX))

end Diagonal

end AlgebraicGeometry.Space

end
