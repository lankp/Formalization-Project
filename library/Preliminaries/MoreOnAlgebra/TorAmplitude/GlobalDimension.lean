/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/GlobalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat

/-!
# Modules and derived tensor products over a ring of finite global dimension

Over a commutative ring of global dimension at most `d`, every module has projective dimension at
most `d`. Tensoring with a fixed complex preserves homotopy equivalences, and derived tensoring with
the module `R` recovers the cohomology of a complex.

These are used for the Tor dimension of modules and complexes over such a ring ([Stacks, Tag 066P]).

## References

* [Stacks Project, Tag 066P](https://stacks.math.columbia.edu/tag/066P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace DCAG.TorAmplitude

universe u v

attribute [local instance] HasDerivedCategory.standard

/-- Tensoring on the left with a fixed complex preserves homotopy equivalences. -/
noncomputable def tensorLeftHomotopyEquiv
    {R : Type u} [CommRing R] (L : CochainComplex (ModuleCat.{u} R) ℤ)
    {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (h : HomotopyEquiv P Q) :
    HomotopyEquiv ((tensorLeft L).obj P) ((tensorLeft L).obj Q) where
  hom := (tensorLeft L).map h.hom
  inv := (tensorLeft L).map h.inv
  homotopyHomInvId := by
    rw [← (tensorLeft L).map_comp, ← (tensorLeft L).map_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂
      (K₁ := L) (L₁ := L) (K₂ := P) (L₂ := P) (f₁ := 𝟙 L) h.homotopyHomInvId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
  homotopyInvHomId := by
    rw [← (tensorLeft L).map_comp, ← (tensorLeft L).map_id]
    exact HomologicalComplex.mapBifunctorMapHomotopy₂
      (K₁ := L) (L₁ := L) (K₂ := Q) (L₂ := Q) (f₁ := 𝟙 L) h.homotopyInvHomId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)

/-- Over a ring of global dimension at most `d`, every module has projective dimension at
most `d`. -/
theorem hasProjectiveDimensionLE_of_globalDimension_le (R : Type u) [CommRing R] (d : ℕ)
    (hR : ringGlobalDimension R ≤ d) (M : ModuleCat.{u} R) :
    HasProjectiveDimensionLE M d := by
  rw [← projectiveDimension_le_iff]
  exact (le_iSup (fun N : ModuleCat.{u} R ↦ projectiveDimension N) M).trans hR

/-- Derived tensoring with the unit module `R` recovers the cohomology of the complex. -/
noncomputable def derivedTensorHomologyUnitIso (R : Type u) [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology K (ModuleCat.of R R) i ≅
      K.homology i := by
  let P := ProjectiveResolution.of (ModuleCat.of R R)
  let Q := ProjectiveResolution.self (ModuleCat.of R R)
  let e := ProjectiveResolution.homotopyEquiv P Q
  let ee := FaithfullyFlat.homotopyEquivExtendDownNat e
  let te := tensorLeftHomotopyEquiv K ee
  let eu : Q.complex.extend ComplexShape.embeddingDownNat ≅
      HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat (ModuleCat.of R R) 0 0 rfl
  exact (te.toHomologyIso i).trans
    (((HomologicalComplex.homologyFunctor _ _ i).mapIso ((tensorLeft K).mapIso eu)).trans
      ((HomologicalComplex.homologyFunctor _ _ i).mapIso
        (HomologicalComplex.rightUnitor K)))

end DCAG.TorAmplitude
