/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapCard/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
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
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist

/-!
# The morphism of `Proj` induced by a graded ring map, on standard opens

A graded ring map `ψ : 𝒜 →+*ᵍ ℬ` induces a morphism `r_ψ : U(ψ) ⟶ Proj 𝒜` on an open `U(ψ)`
of `Proj ℬ`, the `hom` of `DCAG.AlgebraicGeometry.ProjTwistCompare.projMapData`.

## Main results

* `DCAG.AlgebraicGeometry.ProjMapCard.projMapData_basicOpen`: the preimage of `D₊(f)` is
  `U(ψ) ∩ D₊(ψ f)`.
* `DCAG.AlgebraicGeometry.ProjMapCard.projMapData_awayToSection`: over `D₊(f)` the morphism is given
  by `𝒜_{(f)} → ℬ_{(ψ f)}`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.ProjMapCard

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The preimage of `D₊(f)` under `r_ψ` is `U(ψ) ∩ D₊(ψ f)` ([Stacks, Tag 01MY], part (2)). -/
theorem projMapData_basicOpen (ψ : 𝒜 →+*ᵍ ℬ)
    (f : A) (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (projMapData 𝒜 ℬ ψ).hom ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f =
      (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f) :=
  mapHom_preimage_basicOpen 𝒜 ℬ ψ f d hf hd

/-- On `U(ψ) ∩ D₊(ψ f)`, the morphism `r_ψ` is given by the map `𝒜_{(f)} → ℬ_{(ψ f)}`
([Stacks, Tag 01MY], part (2)). -/
theorem projMapData_awayToSection (ψ : 𝒜 →+*ᵍ ℬ)
    (f : A) (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
      Scheme.Hom.appLE (projMapData 𝒜 ℬ ψ).hom
        (AlgebraicGeometry.Proj.basicOpen 𝒜 f)
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
        (by rw [projMapData_basicOpen 𝒜 ℬ ψ f d hf hd]) =
    CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ f) ≫
      AlgebraicGeometry.Proj.awayToSection ℬ (ψ f) ≫
        Scheme.Hom.appLE (mapDomain 𝒜 ℬ ψ).ι
          (AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
          ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
          le_rfl :=
  awayToSection_comp_appLE_mapHom 𝒜 ℬ ψ f d hf hd

end DCAG.AlgebraicGeometry.ProjMapCard
