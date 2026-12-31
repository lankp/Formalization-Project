/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/
AbelianHigherDirectImageSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Higher direct images as associated sheaves

Let `u : D ⥤ C` be a continuous functor of sites, which defines a direct image `f_*` of sheaves with
values in an abelian category `A`. Then `R^p f_* F` is the sheaf associated to the presheaf
`V ↦ H^p(u(V), F)`, naturally in `F`. For the site `C` only enough injective sheaves are needed; the
categories need not be small.

The presheaf is the `p`-th right derived functor of the functor that maps `F` to the presheaf
`V ↦ F(u(V))`.

## Main definitions

* `DCAG.Cohomology.SheafifiedHigherDirectImage.pushforwardCohomologyPresheaf`: the presheaf
  `V ↦ F(u(V))`.
* `DCAG.Cohomology.SheafifiedHigherDirectImage.rightDerivedPushforwardIso`: the isomorphism of
  `R^p f_*` with the associated sheaf.
* `DCAG.Cohomology.SheafifiedHigherDirectImage.pushforwardCohomologyPresheafEvaluationIso`: the
  value at `V` of the derived presheaf is `H^p(u(V), F)`.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.SheafifiedHigherDirectImage

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  (u : D ⥤ C) [u.IsContinuous J K]

/-- The functor that maps a sheaf `F` to the presheaf `V ↦ F(u(V))`. -/
def pushforwardCohomologyPresheaf : Sheaf K A ⥤ (Dᵒᵖ ⥤ A) :=
  sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj u.op

/-- The functor `pushforwardCohomologyPresheaf` is additive. -/
instance additive_pushforwardCohomologyPresheaf :
    (pushforwardCohomologyPresheaf (K := K) A u).Additive where
  map_add := rfl

/-- The functor from presheaves to the associated sheaves is exact. -/
theorem preservesHomology_presheafToSheaf : (presheafToSheaf J A).PreservesHomology := by
  have hzero : (presheafToSheaf J A).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hcolim : PreservesFiniteColimits (presheafToSheaf J A) := by
    have hbig := (sheafificationAdjunction J A).leftAdjoint_preservesColimits
    exact ⟨fun _ _ _ ↦ hbig.preservesColimitsOfShape⟩
  exact Functor.preservesHomologyOfExact _

attribute [local instance] preservesHomology_presheafToSheaf

/-- The direct image `f_* F` is the sheaf associated to the presheaf `V ↦ F(u(V))`. -/
@[sga "4 VIII 5.1" "q = 0"]
def pushforwardCohomologyPresheafCompSheafification :
    pushforwardCohomologyPresheaf (K := K) A u ⋙ presheafToSheaf J A ≅
      u.sheafPushforwardContinuous A J K :=
  Functor.isoWhiskerLeft (u.sheafPushforwardContinuous A J K)
      (asIso (sheafificationAdjunction J A).counit) ≪≫
    (u.sheafPushforwardContinuous A J K).rightUnitor

variable [EnoughInjectives (Sheaf K A)]

/-- The higher direct image `R^p f_* F` is the sheaf associated to the presheaf `V ↦ H^p(u(V), F)`,
naturally in `F`. -/
@[ega "0 12.2.1" "more general",
  sga "4 V 5.1" "Clause 1), special case",
  sga "4 VIII 5.1" "more general"]
def rightDerivedPushforwardIso (p : ℕ) :
    (u.sheafPushforwardContinuous A J K).rightDerived p ≅
      (pushforwardCohomologyPresheaf (K := K) A u).rightDerived p ⋙ presheafToSheaf J A :=
  (Functor.rightDerivedIsoOfNatIso
      (pushforwardCohomologyPresheafCompSheafification A u) p).symm ≪≫
    Functor.rightDerivedCompIso (pushforwardCohomologyPresheaf (K := K) A u)
      (presheafToSheaf J A) p

/-- The value at `V` of the `p`-th right derived functor of `pushforwardCohomologyPresheaf` is
`H^p(u(V), F)`, that is, the `p`-th right derived functor of `F ↦ F(u(V))`. -/
def pushforwardCohomologyPresheafEvaluationIso (p : ℕ) (V : D) :
    (pushforwardCohomologyPresheaf (K := K) A u ⋙ (evaluation Dᵒᵖ A).obj (op V)).rightDerived p ≅
      (pushforwardCohomologyPresheaf (K := K) A u).rightDerived p ⋙
        (evaluation Dᵒᵖ A).obj (op V) :=
  letI : ((evaluation Dᵒᵖ A).obj (op V)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  Functor.rightDerivedCompIso (pushforwardCohomologyPresheaf (K := K) A u)
    ((evaluation Dᵒᵖ A).obj (op V)) p

end DCAG.Cohomology.SheafifiedHigherDirectImage

end
