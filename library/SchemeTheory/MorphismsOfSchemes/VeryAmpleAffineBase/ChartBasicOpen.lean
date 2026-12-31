/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/ChartBasicOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Mathlib.Tactic.ReduceModChar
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
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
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
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.ChartLocalization

/-!
# Basic opens of a chart of `Proj`

Let `𝒜` be a graded ring and `f` a homogeneous element of positive degree. The open `D₊(f)` of `Proj
𝒜` is the spectrum of `𝒜₍f₎`.

## Main results

* `DCAG.ProjChartBasicOpen.basicOpen_awayToSection_mk`: the function `a / f ^ n` on `D₊(f)` is
  invertible exactly on `D₊(f) ⊓ D₊(a)`.

## References

* [Stacks Project, Tag 01M3](https://stacks.math.columbia.edu/tag/01M3)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u w

namespace DCAG.ProjChartBasicOpen

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {d : ℕ}

/-- The isomorphism `𝒜₍f₎ ⟶ Γ(Proj 𝒜, D₊(f))` is compatible with the morphisms of the spectra to
`Proj 𝒜`. -/
theorem SpecMap_awayToSection_awayι (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf hd =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec := by
  have key : Spec.map (Proj.awayToSection 𝒜 f) ≫ (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).isoSpec.inv := by
    rw [Iso.comp_inv_eq, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, ← Category.assoc,
      IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp]
  rw [Proj.awayι, ← Category.assoc, key, IsAffineOpen.isoSpec_inv_ι]

/-- The preimage of an open in `Spec Γ(Proj 𝒜, D₊(f))` is the preimage of its preimage in `Spec
𝒜₍f₎`. -/
theorem fromSpec_preimage (hf : f ∈ 𝒜 d) (hd : 0 < d) (W : (AlgebraicGeometry.Proj 𝒜).Opens) :
    (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ⁻¹ᵁ W =
      Spec.map (Proj.awayToSection 𝒜 f) ⁻¹ᵁ (Proj.awayι 𝒜 f hf hd ⁻¹ᵁ W) := by
  rw [← SpecMap_awayToSection_awayι 𝒜 hf hd, Scheme.Hom.comp_preimage]

/-- The preimage of `D₊(a f)` in `Spec Γ(Proj 𝒜, D₊(f))` is the basic open of `a / f ^ n`. -/
theorem fromSpec_preimage_basicOpen_mul (hf : f ∈ 𝒜 d) (hd : 0 < d) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 (n • d)) (hg : a * f ∈ 𝒜 (n * d + d)) (he : 0 < n * d + d) :
    (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 (a * f) =
      PrimeSpectrum.basicOpen ((Proj.awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha)) := by
  rw [fromSpec_preimage 𝒜 hf hd, Proj.awayι_preimage_basicOpen 𝒜 hf hd hg he,
    ProjectiveSpectrum.isLocalizationElem_eq_pow 𝒜 hf n a ha hg, SpecMap_preimage_basicOpen,
    map_pow, PrimeSpectrum.basicOpen_pow _ d hd]

/-- The function `a / f ^ n` on `D₊(f)` is invertible exactly on `D₊(f) ⊓ D₊(a)`. -/
theorem basicOpen_awayToSection_mk (hf : f ∈ 𝒜 d) (hd : 0 < d) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 (n • d)) :
    (AlgebraicGeometry.Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha)) =
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 a := by
  have hg : a * f ∈ 𝒜 (n * d + d) := by
    simpa [smul_eq_mul] using SetLike.mul_mem_graded ha hf
  have he : 0 < n * d + d := Nat.lt_of_lt_of_le hd (Nat.le_add_left d _)
  have hfg : Proj.basicOpen 𝒜 (a * f) ≤ Proj.basicOpen 𝒜 f :=
    Proj.basicOpen_mono 𝒜 f (a * f) ⟨a, mul_comm a f⟩
  have hrange : (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec.opensRange =
      Proj.basicOpen 𝒜 f := IsAffineOpen.opensRange_fromSpec _
  have hpre : (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ⁻¹ᵁ
        ((AlgebraicGeometry.Proj 𝒜).basicOpen
          ((Proj.awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha))) =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 (a * f) := by
    rw [IsAffineOpen.fromSpec_preimage_basicOpen,
      fromSpec_preimage_basicOpen_mul 𝒜 hf hd n a ha hg he]
  have himage : ∀ V ≤ Proj.basicOpen 𝒜 f,
      (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ''ᵁ
        ((Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec ⁻¹ᵁ V) = V := fun V hV ↦ by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange]
    exact inf_eq_right.mpr hV
  rw [← himage _ (Scheme.basicOpen_le _ _), hpre, himage _ hfg, Proj.basicOpen_mul, inf_comm]

end DCAG.ProjChartBasicOpen
