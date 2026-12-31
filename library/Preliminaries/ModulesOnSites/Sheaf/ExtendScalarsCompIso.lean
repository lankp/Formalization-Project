/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtendScalarsCompIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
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
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Extension of scalars along a composition

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG.Sheaves.RingedToposModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A₁ A₂ A₃ : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Extension of scalars along `θ₂ ∘ θ₁` is that along `θ₁` followed by that along `θ₂`. -/
noncomputable def extendScalarsCompIso (θ₁ : A₁ ⟶ A₂) (θ₂ : A₂ ⟶ A₃)
    (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
    (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
    (h₃ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₃)) :
    extendScalars J (θ₁ ≫ θ₂) h₁ h₃ ≅
      extendScalars J θ₁ h₁ h₂ ⋙ extendScalars J θ₂ h₂ h₃ :=
  Adjunction.leftAdjointUniq (extendRestrictScalarsAdjunction J (θ₁ ≫ θ₂) h₁ h₃)
    ((extendRestrictScalarsAdjunction J θ₁ h₁ h₂).comp
      (extendRestrictScalarsAdjunction J θ₂ h₂ h₃))

/-- Extension of scalars along an isomorphism preserves finite limits. -/
theorem preservesFiniteLimits_extendScalars_of_iso (θ : A₁ ⟶ A₂)
    (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
    (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
    (e : commRingSheaf J A₁ h₁ ≅ commRingSheaf J A₂ h₂)
    (he : e.hom = commRingSheafMap J θ h₁ h₂) :
    PreservesFiniteLimits (extendScalars J θ h₁ h₂) := by
  have adj₂ : (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso e).functor ⊣
      SheafOfModules.restrictScalars (commRingSheafMap J θ h₁ h₂) :=
    (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso e).toAdjunction.ofNatIsoRight
      (eqToIso (congrArg SheafOfModules.restrictScalars he))
  have hpres : PreservesFiniteLimits
      (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso e).functor := inferInstance
  exact preservesFiniteLimits_of_natIso
    (Adjunction.leftAdjointUniq (extendRestrictScalarsAdjunction J θ h₁ h₂) adj₂).symm

/-- Let `θ₁` be an isomorphism. If extension of scalars along `θ₂` preserves finite limits, then so
does that along `θ₂ ∘ θ₁`. -/
theorem preservesFiniteLimits_extendScalars_comp_iso (θ₁ : A₁ ⟶ A₂) (θ₂ : A₂ ⟶ A₃)
    (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
    (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
    (h₃ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₃))
    (e : commRingSheaf J A₁ h₁ ≅ commRingSheaf J A₂ h₂)
    (he : e.hom = commRingSheafMap J θ₁ h₁ h₂)
    (h : PreservesFiniteLimits (extendScalars J θ₂ h₂ h₃)) :
    PreservesFiniteLimits (extendScalars J (θ₁ ≫ θ₂) h₁ h₃) := by
  have h₀ : PreservesFiniteLimits (extendScalars J θ₁ h₁ h₂) :=
    preservesFiniteLimits_extendScalars_of_iso J θ₁ h₁ h₂ e he
  have : PreservesFiniteLimits (extendScalars J θ₁ h₁ h₂ ⋙ extendScalars J θ₂ h₂ h₃) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (extendScalarsCompIso J θ₁ θ₂ h₁ h₂ h₃).symm

end DCAG.Sheaves.RingedToposModules
