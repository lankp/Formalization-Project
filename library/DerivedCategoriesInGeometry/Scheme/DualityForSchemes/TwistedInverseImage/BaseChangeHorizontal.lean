/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangeCompositionOnRingedTopoi
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangePastingOnRingedTopoi

/-!
# Base change for the twisted inverse image along a horizontal row of two squares

Let

```
X'' --k'--> X' --k--> X
|f''        |f'       |f
Y'' --l'--> Y' --l--> Y
```

be two cartesian squares of schemes placed side by side. [Stacks, Tag 0ATR] (Lemma 48.5.2) says
that, for quasi-compact quasi-separated schemes with `f`, `l` and `f'`, `l'` Tor-independent, the
base change maps of [Stacks, Tag 0AA6] for the two squares compose to the base change map for the
outer rectangle. That is what is proved here, as
`DCAG.Duality.twistedInverseImageBaseChangeMap_hcomp`.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedPullbackCompIsoConj` — the composition formula
  `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` on the quasi-coherent derived categories, as the conjugate of the
  composition formula for derived direct image.

## Main results

All in the namespace `DCAG.Duality`.

## Route

The comparison of derived direct image around the rectangle is that of its transpose read
backwards, and the transpose is a vertical stack, so
`DCAG.Duality.quasiCoherentDerivedPushforwardSquareIso_vcomp` gives it as a horizontal paste of
the comparisons of the two squares. `ξ` is the mate of that comparison under the twisted inverse
image adjunctions of the three *vertical* morphisms, none of which is composite, so the first
identity is `CategoryTheory.mateEquiv_vcomp`, with no trade of adjunctions. The base change map
is the mate of `ξ⁻¹` under the derived adjunctions of the *horizontal* morphisms, two of which are
composite, and here the composite adjunction is traded for the adjunction of the composite by the
composition formula for derived pullback, which is defined as the conjugate of the one for derived
direct image so that the trade is by construction.

## References

* [Stacks Project, Tag 0ATR](https://stacks.math.columbia.edu/tag/0ATR)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0ATQ](https://stacks.math.columbia.edu/tag/0ATQ)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.ObjectProperty
open DCAG.Cohomology.DerivedBaseChangePasting (mate_twoSquare_paste)

open scoped CategoryTheory.TwoSquare

universe u

namespace DCAG.Duality

/-! ### The composition formula for derived pullback, as a conjugate -/

section PullbackComp

variable {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
  (hpusha : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward a).obj K.obj)).IsQuasicoherent)
  (hpushb : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor Z.Modules i).obj
      ((derivedPushforward b).obj K.obj)).IsQuasicoherent)
  (hpushab : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Z.Modules i).obj
      ((derivedPushforward (a ≫ b)).obj K.obj)).IsQuasicoherent)
  (hpulla : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback a).obj K.obj)).IsQuasicoherent)
  (hpullb : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPullback b).obj K.obj)).IsQuasicoherent)
  (hpullab : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback (a ≫ b)).obj K.obj)).IsQuasicoherent)

/-- **The composition formula `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` on the quasi-coherent derived
categories**: the conjugate, under the derived adjunctions `L(a ≫ b)^* ⊣ R(a ≫ b)_*` and
`Lb^* ⋙ La^* ⊣ Ra_* ⋙ Rb_*`, of the composition formula for derived direct image. -/
def quasiCoherentDerivedPullbackCompIsoConj :
    quasiCoherentDerivedPullback b hpullb ⋙ quasiCoherentDerivedPullback a hpulla ≅
      quasiCoherentDerivedPullback (a ≫ b) hpullab :=
  (conjugateIsoEquiv (quasiCoherentDerivedAdjunction (a ≫ b) hpullab hpushab)
      ((quasiCoherentDerivedAdjunction b hpullb hpushb).comp
        (quasiCoherentDerivedAdjunction a hpulla hpusha))).symm
    (quasiCoherentDerivedPushforwardCompIso a b hpusha hpushb hpushab).symm

end PullbackComp

end DCAG.Duality

end
