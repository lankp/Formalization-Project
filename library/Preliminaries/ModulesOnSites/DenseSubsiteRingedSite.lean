/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/DenseSubsiteRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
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
public import Mathlib.RingTheory.PicardGroup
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
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.InvertibleRankOne
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.LocallyRingedSites.OneIsNeverZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The restriction of a ringed site to a dense subsite

Let `X` be a ringed site and `G : C ⥤ X.C` a dense subsite with topology `J`. The restriction of the
structure sheaf makes `(C, J)` a ringed site.

## Main definitions

* `AlgebraicGeometry.RingedSite.denseRestrict`: the restricted ringed site.

## Main results

* `AlgebraicGeometry.RingedSite.isLocallyRinged_denseRestrict`: the restriction of a locally ringed
  site is locally ringed.

## References

* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU), the Comparison Lemma
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 05D7](https://stacks.math.columbia.edu/tag/05D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u₁ v₁ u₂ v₂

attribute [local instance] CategoryTheory.hasInitialSheafOfTypes

namespace AlgebraicGeometry.RingedSite

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (X : RingedSite.{u₂, v₂, w}) (G : C ⥤ X.C) [G.IsDenseSubsite J X.J]

/-- The restriction of the ringed site `X` to a dense subsite `(C, J)`: its structure sheaf is the
restriction of `𝒪_X` along `G`. -/
def denseRestrict : RingedSite.{u₁, v₁, w} where
  C := C
  J := J
  O := (G.sheafPushforwardContinuous CommRingCat.{w} J X.J).obj X.O

/-- The underlying category of the restriction is `C`. -/
@[simp]
theorem denseRestrict_C : (denseRestrict J X G).C = C := rfl

/-- The topology of the restriction is `J`. -/
@[simp]
theorem denseRestrict_J : (denseRestrict J X G).J = J := rfl

/-- The structure sheaf of the restriction is the restriction of `𝒪_X` along `G`. -/
@[simp]
theorem denseRestrict_O :
    (denseRestrict J X G).O = (G.sheafPushforwardContinuous CommRingCat.{w} J X.J).obj X.O :=
  rfl

/-- Presheaves of abelian groups on the restriction have a sheafification if those on `(C, J)` do.
-/
instance hasSheafify_denseRestrict [HasSheafify J AddCommGrpCat.{w}] :
    HasSheafify (denseRestrict J X G).J AddCommGrpCat.{w} :=
  inferInstanceAs (HasSheafify J AddCommGrpCat.{w})

/-- The empty sieve covers an object of a dense subsite if and only if it covers its image. -/
theorem bot_mem_iff_bot_mem (U : C) :
    (⊥ : Sieve U) ∈ J U ↔ (⊥ : Sieve (G.obj U)) ∈ X.J (G.obj U) := by
  rw [← Sieve.functorPushforward_bot G U]
  exact (G.functorPushforward_mem_iff J X.J).symm

/-- If `1` is nowhere zero on `X`, it is nowhere zero on the restriction to a dense subsite. -/
theorem isIso_oneIsNeverZero_denseRestrict (hX : IsIso (oneIsNeverZero X)) :
    IsIso (oneIsNeverZero (denseRestrict J X G)) :=
  (DCAG.Sheaves.LocallyRingedSite.isIso_oneIsNeverZero_iff
      (J := (denseRestrict J X G).J) (denseRestrict J X G).O).2 fun U hU =>
    (DCAG.Sheaves.LocallyRingedSite.isIso_oneIsNeverZero_iff (J := X.J) X.O).1 hX (G.obj U)
      fun h => hU ((bot_mem_iff_bot_mem J X G U).2 h)

/-- If for every section `f` of `𝒪_X` locally `f` or `1 - f` is a unit, the same holds on the
restriction to a dense subsite. -/
theorem locallyEitherUnit_denseRestrict (hX : LocallyEitherUnit X.O) :
    LocallyEitherUnit (denseRestrict J X G).O := by
  intro U f
  obtain ⟨S, hS, hP⟩ := hX (G.obj U) f
  refine ⟨S.functorPullback G, G.cover_lift J X.J hS, fun {V} g hg => ?_⟩
  exact hP (G.map g) hg

/-- The restriction of a locally ringed site to a dense subsite is locally ringed ([Stacks, Tag
04EU]). -/
theorem isLocallyRinged_denseRestrict (hX : IsLocallyRinged X) :
    IsLocallyRinged (denseRestrict J X G) :=
  ⟨isIso_oneIsNeverZero_denseRestrict J X G hX.1,
    locallyEitherUnit_denseRestrict J X G hX.2⟩

end AlgebraicGeometry.RingedSite

end
