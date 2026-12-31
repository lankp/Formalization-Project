/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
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
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerArbitraryIndex
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPresentationExact
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Presentations of exterior powers

## References

* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
  TopologicalSpace RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

section General

variable {X : RingedSpace.{u, u}}
  {S : ShortComplex (SheafOfModules.{u}
    (toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf))}

/-- Let `M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be exact with `M₁` and `M₂` free. Then `Λⁿ M₃`, for `n ≥ 1`, is the
cokernel of a morphism of free modules to `Λⁿ M₂`. -/
theorem exists_free_exteriorPower_presentation (hS : S.Exact) (hg : Epi S.g)
    (A₂ : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology X.carrier) S.X₂)
    (A₃ : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology X.carrier) S.X₃)
    (I₂ I₁ : Type u)
    (e₂ : S.X₁ ≅ _root_.SheafOfModules.free
      (R := toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf) I₂)
    (e₁ : S.X₂ ≅ _root_.SheafOfModules.free
      (R := toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf) I₁)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (T : ShortComplex (SheafOfModules.{u}
        (toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf))) (J K : Type u),
      (Finite I₂ → Finite I₁ → Finite J) ∧ (Finite I₁ → Finite K) ∧
      T.X₁ = ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(X).presheaf, (X).IsSheaf⟩).obj S.X₁).obj
          (A₂.exteriorPower (n - 1)) ∧
      T.X₂ = A₂.exteriorPower n ∧
      T.X₃ = A₃.exteriorPower n ∧
      T.Exact ∧ Epi T.g ∧
      Nonempty (T.X₁ ≅ _root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf) J) ∧
      Nonempty (T.X₂ ≅ _root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology X.carrier) X.sheaf) K) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by lia⟩
  have _ := hg
  let _ : LinearOrder I₁ := IsWellOrder.linearOrder WellOrderingRel
  have hex := _root_.SheafOfModules.ExtPresentation.exteriorPresentation_exact
    (A' := A₂.exterior) (B' := A₃.exterior) A₂.exteriorGenerator A₃.exteriorGenerator
    A₂.exterior_isExteriorAlgebra A₃.exterior_isExteriorAlgebra S.g S.f S.zero hS m
  refine ⟨_, I₂ × ↥(Set.powersetCard I₁ m), ↥(Set.powersetCard I₁ (m + 1)),
    fun h₂ h₁ ↦ ?_, fun h₁ ↦ ?_, rfl, rfl, rfl,
    hex.1,
    hex.2,
    ⟨tensorIsoFree (Opens.grothendieckTopology X.carrier) e₂
      (exteriorPowerFreeIsoOfIsoAnyIndex (Opens.grothendieckTopology X.carrier) I₁ m A₂ e₁)⟩,
    ⟨exteriorPowerFreeIsoOfIsoAnyIndex
      (Opens.grothendieckTopology X.carrier) I₁ (m + 1) A₂ e₁⟩⟩
  · have := h₂
    have := h₁
    exact inferInstance
  · have := h₁
    exact inferInstance

end General

end DCAG.SheafOfModules
