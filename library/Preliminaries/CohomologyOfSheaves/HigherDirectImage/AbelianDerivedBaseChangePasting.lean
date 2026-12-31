/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianDerivedBaseChangePasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.DerivedCategories.DerivedCategory.ExactCompositionComparison
public import Preliminaries.DerivedCategories.Shift.ComputesShift
import Preliminaries.Categories.Comma.Over.EssentiallySmall
import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
import Preliminaries.CommutativeAlgebra.Unramified.Properties
import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
import Preliminaries.SetTheory.Cutoff
import Preliminaries.SetTheory.Topologies.Etale
import Preliminaries.SheavesOfModules.RingedSpace.Flat
import Preliminaries.SitesAndSheaves.CoverLifting
import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismCriteria
import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
import Preliminaries.SitesAndSheaves.SlicePost.Continuous
import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Preliminaries.Topology.Separation.IsolatedPoint
import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.AbstractPasting

/-!
# The pasting law for the derived base change map

For two horizontally composable commutative squares of additive functors

```
A₀ --V₁--> A₁ --V₂--> A₂
|P₀         |P₁        |P₂
v           v          v
B₀ --U₁--> B₁ --U₂--> B₂
```

with `U₁`, `U₂`, `U`, `V₂` exact and isomorphisms `cU : U₁ ⋙ U₂ ≅ U` and `cV : V₁ ⋙ V₂ ≅ V`, the
derived comparison of the outer rectangle is the composite of the derived comparisons of the two
squares, read through `RU₁ ⋙ RU₂ ≅ RU` and `RV₁ ⋙ RV₂ ≅ RV`.
`DCAG.Cohomology.BaseChange.derived_paste` is the case in which `cU` and `cV` are identities.

## Main definitions

* `DCAG.Cohomology.BaseChange.derivedPaste`: the pasted comparison `RP₀ ⋙ RU ⟶ RV ⋙ RP₂`.

## Main results

* `DCAG.Cohomology.BaseChange.derived_eq_derivedPaste`: the pasting law, for transformations.
* `DCAG.Cohomology.BaseChange.derived_eq_derivedPaste_app`: the pasting law at an object.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### `onHomotopy` at a bounded below complex -/

section Components

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
  (τ : F ⋙ G ⟶ G' ⋙ F')
  (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)

/-- The components of `onHomotopy`, with the degreewise comparison given by `mapSquarePlus`. -/
theorem onHomotopy_app_mapSquarePlus (K : HomotopyCategory.Plus A) :
    (onHomotopy F F' G G' τ e).app K =
      e.inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map ((mapSquarePlus F F' G G' τ).app K) ≫
          F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
            F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K) :=
  (onHomotopy_app F F' G G' τ e K).trans
    (congrArg
      (fun m ↦ e.inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map m ≫
          F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
            F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K))
      (mapSquarePlus_app F F' G G' τ K).symm)

end Components

/-! ### The pasting law -/

section Paste

variable {A₀ A₁ A₂ B₀ B₁ B₂ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂]
  [Category* B₀] [Category* B₁] [Category* B₂]
  [Abelian A₀] [Abelian A₁] [Abelian A₂]
  [Abelian B₀] [Abelian B₁] [Abelian B₂]
  [EnoughInjectives A₀] [EnoughInjectives A₁] [EnoughInjectives A₂]
  [EnoughInjectives B₀] [EnoughInjectives B₁]
  (P₀ : A₀ ⥤ B₀) (P₁ : A₁ ⥤ B₁) (P₂ : A₂ ⥤ B₂)
  (U₁ : B₀ ⥤ B₁) (U₂ : B₁ ⥤ B₂) (U : B₀ ⥤ B₂)
  (V₁ : A₀ ⥤ A₁) (V₂ : A₁ ⥤ A₂) (V : A₀ ⥤ A₂)
  [P₀.Additive] [P₁.Additive] [P₂.Additive]
  [U₁.Additive] [U₂.Additive] [U.Additive]
  [V₁.Additive] [V₂.Additive] [V.Additive]
  [PreservesFiniteLimits U₁] [PreservesFiniteColimits U₁]
  [PreservesFiniteLimits U₂] [PreservesFiniteColimits U₂]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V₂] [PreservesFiniteColimits V₂]
  (cU : U₁ ⋙ U₂ ≅ U) (cV : V₁ ⋙ V₂ ≅ V)
  (τ : P₀ ⋙ U ⟶ V ⋙ P₂) (τ₁ : P₀ ⋙ U₁ ⟶ V₁ ⋙ P₁) (τ₂ : P₁ ⋙ U₂ ⟶ V₂ ⋙ P₂)

/-- The derived comparisons of the two squares, pasted through the comparisons of the derived
composite horizontal functors. -/
def derivedPaste :
    P₀.rightDerivedFunctorPlus ⋙ U.rightDerivedFunctorPlus ⟶
      V.rightDerivedFunctorPlus ⋙ P₂.rightDerivedFunctorPlus :=
  Functor.whiskerLeft P₀.rightDerivedFunctorPlus
      (Functor.rightDerivedFunctorPlusCompIsoOfExact U₁ U₂ U cU).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (derived P₀ P₁ U₁ V₁ τ₁ (asIso U₁.rightDerivedFunctorPlusUnith))
      U₂.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft V₁.rightDerivedFunctorPlus
      (derived P₁ P₂ U₂ V₂ τ₂ (asIso U₂.rightDerivedFunctorPlusUnith)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.rightDerivedFunctorPlusCompIsoOfExact V₁ V₂ V cV).hom
      P₂.rightDerivedFunctorPlus

omit [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
/-- The components of `DCAG.Cohomology.BaseChange.derivedPaste`. -/
theorem derivedPaste_app (M : DerivedCategory.Plus A₀) :
    (derivedPaste P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ₁ τ₂).app M =
      (Functor.rightDerivedFunctorPlusCompIsoOfExact U₁ U₂ U cU).inv.app
          (P₀.rightDerivedFunctorPlus.obj M) ≫
        U₂.rightDerivedFunctorPlus.map
            ((derived P₀ P₁ U₁ V₁ τ₁ (asIso U₁.rightDerivedFunctorPlusUnith)).app M) ≫
          (derived P₁ P₂ U₂ V₂ τ₂ (asIso U₂.rightDerivedFunctorPlusUnith)).app
              (V₁.rightDerivedFunctorPlus.obj M) ≫
            P₂.rightDerivedFunctorPlus.map
              ((Functor.rightDerivedFunctorPlusCompIsoOfExact V₁ V₂ V cV).hom.app M) := by
  simp only [derivedPaste, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator, Category.id_comp]

/-- The units of `RP₂`, `RV₂` and `RV₁`, followed by the comparison `RV₁ ⋙ RV₂ ≅ RV`, are the
degreewise comparison `V₁ ⋙ V₂ ≅ V` followed by the units of `RP₂` and `RV`. -/
theorem derivedPaste_target_fac (K : HomotopyCategory.Plus A₀) :
    P₂.rightDerivedFunctorPlusUnith.app
          (V₂.mapHomotopyCategoryPlus.obj (V₁.mapHomotopyCategoryPlus.obj K)) ≫
        P₂.rightDerivedFunctorPlus.map
            (V₂.rightDerivedFunctorPlusUnith.app (V₁.mapHomotopyCategoryPlus.obj K)) ≫
          P₂.rightDerivedFunctorPlus.map
              (V₂.rightDerivedFunctorPlus.map (V₁.rightDerivedFunctorPlusUnith.app K)) ≫
            P₂.rightDerivedFunctorPlus.map
              ((Functor.rightDerivedFunctorPlusCompIsoOfExact V₁ V₂ V cV).hom.app
                (DerivedCategory.Plus.Qh.obj K)) =
      DerivedCategory.Plus.Qh.map
          (P₂.mapHomotopyCategoryPlus.map
            ((Functor.mapHomotopyCategoryPlusCompIso cV).hom.app K)) ≫
        P₂.rightDerivedFunctorPlusUnith.app (V.mapHomotopyCategoryPlus.obj K) ≫
          P₂.rightDerivedFunctorPlus.map (V.rightDerivedFunctorPlusUnith.app K) := by
  rw [reassoc_of% (P₂.rightDerivedFunctorPlusUnith.naturality _), ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ P₂.rightDerivedFunctorPlus.map g)
    (Functor.rightDerivedFunctorPlusCompIsoOfExact_fac V₁ V₂ V cV K)

/-- The unit of `RP₀` followed by the pasted derived comparison is `onHomotopy` of the outer
rectangle. -/
theorem onHomotopy_eq_unit_comp_derivedPaste_app
    (hτ : ∀ X, τ.app X = cU.inv.app (P₀.obj X) ≫ U₂.map (τ₁.app X) ≫
      τ₂.app (V₁.obj X) ≫ P₂.map (cV.hom.app X))
    (K : HomotopyCategory.Plus A₀) :
    (onHomotopy P₀ P₂ U V τ (asIso U.rightDerivedFunctorPlusUnith)).app K =
      U.rightDerivedFunctorPlus.map (P₀.rightDerivedFunctorPlusUnith.app K) ≫
        (derivedPaste P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ₁ τ₂).app
          (DerivedCategory.Plus.Qh.obj K) := by
  have hnat0 := (Functor.rightDerivedFunctorPlusCompIsoOfExact U₁ U₂ U cU).inv.naturality
    (P₀.rightDerivedFunctorPlusUnith.app K)
  have hfac1 := derived_fac_app P₀ P₁ U₁ V₁ τ₁ (asIso U₁.rightDerivedFunctorPlusUnith) K
  have hfac2 := derived_fac_app P₁ P₂ U₂ V₂ τ₂ (asIso U₂.rightDerivedFunctorPlusUnith)
    (V₁.mapHomotopyCategoryPlus.obj K)
  have hnat2 := (derived P₁ P₂ U₂ V₂ τ₂ (asIso U₂.rightDerivedFunctorPlusUnith)).naturality
    (V₁.rightDerivedFunctorPlusUnith.app K)
  have hnatU := (asIso U₂.rightDerivedFunctorPlusUnith).inv.naturality
    ((mapSquarePlus P₀ P₁ U₁ V₁ τ₁).app K)
  rw [onHomotopy_app_mapSquarePlus,
    mapSquarePlus_paste_app P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ τ₁ τ₂ hτ K]
  simp only [Functor.map_comp, Category.assoc]
  rw [← derivedPaste_target_fac P₂ V₁ V₂ V cV K]
  conv_rhs =>
    rw [derivedPaste_app, reassoc_of% hnat0, ← Functor.map_comp_assoc, hfac1,
      onHomotopy_app_mapSquarePlus]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hnat2, reassoc_of% hfac2, onHomotopy_app_mapSquarePlus]
    simp only [Category.assoc]
    rw [reassoc_of% hnatU,
      reassoc_of% (Functor.rightDerivedFunctorPlusCompIsoOfExact_inv_app U₁ U₂ U cU
        (P₀.mapHomotopyCategoryPlus.obj K))]

/-- **The pasting law for the derived base change comparison.** If the comparison of the outer
rectangle is the paste of the comparisons of the two squares, then its descent is the paste of
their descents. -/
theorem derived_eq_derivedPaste
    (hτ : ∀ X, τ.app X = cU.inv.app (P₀.obj X) ≫ U₂.map (τ₁.app X) ≫
      τ₂.app (V₁.obj X) ≫ P₂.map (cV.hom.app X)) :
    derived P₀ P₂ U V τ (asIso U.rightDerivedFunctorPlusUnith) =
      derivedPaste P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ₁ τ₂ := by
  let _ : (P₀.rightDerivedFunctorPlus ⋙ U.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (Functor.whiskerRight P₀.rightDerivedFunctorPlusUnith U.rightDerivedFunctorPlus ≫
        (Functor.associator _ _ _).hom) (HomotopyCategory.Plus.quasiIso A₀) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
      (fun K ↦ by dsimp; infer_instance)
  refine Functor.rightDerived_ext (P₀.rightDerivedFunctorPlus ⋙ U.rightDerivedFunctorPlus)
    (Functor.whiskerRight P₀.rightDerivedFunctorPlusUnith U.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom) (HomotopyCategory.Plus.quasiIso A₀) _ _ _ ?_
  rw [Category.assoc, derived_fac]
  refine NatTrans.ext (funext fun K ↦ ?_)
  simpa [Functor.associator] using
    onHomotopy_eq_unit_comp_derivedPaste_app P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ τ₁ τ₂ hτ K

/-- **The pasting law for the derived base change comparison, evaluated at an object.** -/
theorem derived_eq_derivedPaste_app
    (hτ : ∀ X, τ.app X = cU.inv.app (P₀.obj X) ≫ U₂.map (τ₁.app X) ≫
      τ₂.app (V₁.obj X) ≫ P₂.map (cV.hom.app X))
    (M : DerivedCategory.Plus A₀) :
    (derived P₀ P₂ U V τ (asIso U.rightDerivedFunctorPlusUnith)).app M =
      (Functor.rightDerivedFunctorPlusCompIsoOfExact U₁ U₂ U cU).inv.app
          (P₀.rightDerivedFunctorPlus.obj M) ≫
        U₂.rightDerivedFunctorPlus.map
            ((derived P₀ P₁ U₁ V₁ τ₁ (asIso U₁.rightDerivedFunctorPlusUnith)).app M) ≫
          (derived P₁ P₂ U₂ V₂ τ₂ (asIso U₂.rightDerivedFunctorPlusUnith)).app
              (V₁.rightDerivedFunctorPlus.obj M) ≫
            P₂.rightDerivedFunctorPlus.map
              ((Functor.rightDerivedFunctorPlusCompIsoOfExact V₁ V₂ V cV).hom.app M) := by
  rw [derived_eq_derivedPaste P₀ P₁ P₂ U₁ U₂ U V₁ V₂ V cU cV τ τ₁ τ₂ hτ, derivedPaste_app]

end Paste

end DCAG.Cohomology.BaseChange

end
