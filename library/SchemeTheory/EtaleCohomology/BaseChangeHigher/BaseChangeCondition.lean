/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BaseChangeCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import SchemeTheory.EtaleCohomology.Comparison.DerivedFunctor
public import Mathlib.CategoryTheory.Sites.EpiMono
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.Descent.PropertyB
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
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
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap

/-!
# The base change condition `BC(f, n, q₀)` for higher direct images

Let `f : X ⟶ S` be a morphism of schemes and let `n` be an integer. Stacks 0F02 introduces the
condition `BC(f, n, q₀)`: for every commutative diagram

```
X  ←--  X'  ←-h-  Y
|f      |f'       |e
S  ←--  S'  ←-g-  T
```

with `X' = X ×_S S'` and `Y = X' ×_{S'} T` and `g` quasi-compact and quasi-separated, and every
abelian sheaf `F` on the small étale site of `T` annihilated by `n`, the base change map
`(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` is an isomorphism for `q ≤ q₀`. This file defines that
condition, together with the base change map it is about.

The base change map on higher direct images is obtained from the canonical derived base change
comparison. The underived map `(f')⁻¹ g_* ⟶ h_* e⁻¹` is the mate of the identification
`e_* g_* ≅ h_* (f')_*` of the two composite direct images of the square, and the derived
comparison `R(f')⁻¹ Rg_* ⟶ Rh_* Re⁻¹` is its descent along the derived-functor unit of `Rg_*`,
which determines it. Taking degree-`q` cohomology recovers the map on higher direct images once
both sides have been identified with cohomology of the derived composites, and both
identifications are constructed rather than assumed: inverse image is exact, so its right
derived functor is itself applied degreewise, whence the comparisons
`H^q(R(f')⁻¹K) ≅ (f')⁻¹H^q(K)` and `Re⁻¹(F[0]) ≅ (e⁻¹F)[0]`; combined with the comparison of
the injective-resolution and bounded-below conventions for the right derived functor, they pin
the degree-`q` map down in every degree rather than only in degree zero.

## Main definitions

* `DCAG.DerivedFunctor.exactMapDerivedCategoryPlusIso`,
  `DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso`,
  `DCAG.DerivedFunctor.exactMapDerivedCategoryPlusSingle`,
  `DCAG.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso` — the right derived functor of
  an exact functor is the functor applied degreewise, hence commutes with cohomology and with
  the degree-`n` embedding.

## References

* [Stacks Project, Tag 0F02](https://stacks.math.columbia.edu/tag/0F02)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.DerivedFunctor

/-! ### An exact functor and right derivation on bounded below derived categories

An exact functor acts on bounded below derived categories degreewise, by
`CategoryTheory.Functor.mapDerivedCategoryPlus`; that action *is* its total right derived
functor, because the derived-functor unit of an exact functor is invertible. Transporting the
degreewise description of the action along that identification gives the two comparisons used
below: the right derived functor of an exact functor commutes with `H^n`, and it sends `X[0]` to
`F(X)[0]`. -/

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The total right derived functor of an exact functor is the functor itself, applied
degreewise.** Both sides lift the degreewise action along the localization of the bounded below
homotopy category, the right derived functor because its unit is invertible for an exact
functor. -/
public def exactMapDerivedCategoryPlusIso :
    F.mapDerivedCategoryPlus ≅ F.rightDerivedFunctorPlus :=
  letI : IsIso F.rightDerivedFunctorPlusUnith :=
    F.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology
  Localization.liftNatIso DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus)
    (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
    F.mapDerivedCategoryPlus F.rightDerivedFunctorPlus
    (F.mapDerivedCategoryPlusFactorsh ≪≫ asIso F.rightDerivedFunctorPlusUnith)

/-- **The right derived functor of an exact functor commutes with cohomology.** The comparison
`H^n(RF(K)) ≅ F(H^n(K))` on the bounded below derived category, obtained from the unbounded
comparison `DCAG.DerivedFunctor.derivedHomologyIso` by identifying `RF` with the degreewise
action. -/
public def exactRightDerivedPlusHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (exactMapDerivedCategoryPlusIso F).symm
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedHomologyIso F n)

/-- **An exact functor commutes with the degree-`n` embedding of the bounded below derived
category.** The restriction to bounded below derived categories of Mathlib's unbounded
comparison `Functor.mapDerivedCategorySingleFunctor`, which exists because the inclusion of the
bounded below subcategory is fully faithful. -/
public def exactMapDerivedCategoryPlusSingle (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (F.mapDerivedCategorySingleFunctor n)

/-- **The right derived functor of an exact functor commutes with the degree-`n` embedding.**
The comparison `F(X)[n] ≅ RF(X[n])`, obtained from `exactMapDerivedCategoryPlusSingle` by
identifying the degreewise action with `RF`. -/
public def exactSingleFunctorRightDerivedPlusIso (n : ℤ) :
    F ⋙ DerivedCategory.Plus.singleFunctor D n ≅
      DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus :=
  (exactMapDerivedCategoryPlusSingle F n).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C n)
      (exactMapDerivedCategoryPlusIso F)

end Exact

end DCAG.DerivedFunctor

namespace DCAG.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

/-- Abelian sheaves on a small étale site have enough injectives: the site is essentially
small, so the category is Grothendieck abelian. -/
public instance smallEtaleAbSheaf_enoughInjectives (X : Scheme.{u}) :
    EnoughInjectives (Sheaf (smallEtaleTopology X) Ab.{u + 1}) := by
  let : EssentiallySmall.{u + 1} X.Etale := inferInstance
  let : IsGrothendieckAbelian.{u + 1} (Sheaf (smallEtaleTopology X) Ab.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1} (smallEtaleTopology X) Ab.{u + 1}
  exact IsGrothendieckAbelian.enoughInjectives

end DCAG.EtaleCohomology

end
