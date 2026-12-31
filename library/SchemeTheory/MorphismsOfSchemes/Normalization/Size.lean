/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Size.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.AlgebraicGeometry.Normalization
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.OpenCover
public import Preliminaries.SetTheory.Pullback

/-!
# The size of a relative normalization

The size of a scheme is the maximum of `ℵ₀`, the number of its affine opens and the cardinalities of
its rings of sections over affine opens (Stacks 000H). The size of a relative normalization is at
most the maximum of the sizes of source and target.

## Main results

* `AlgebraicGeometry.Scheme.mk_sections_le_size_of_isCompact`: the sections over a quasi-compact
  open number at most the size of the scheme.
* `AlgebraicGeometry.Scheme.Hom.size_normalization_le`: the bound for the relative normalization.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

/-- The cardinality of the sections of a scheme over a quasi-compact open is at most the size of the
scheme. -/
theorem Scheme.mk_sections_le_size_of_isCompact (T : Scheme.{u}) (U : T.Opens)
    (hU : IsCompact (U : Set T)) : #Γ(T, U) ≤ T.size := by
  obtain ⟨s, hs, heq⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have : Finite s := hs.to_subtype
  have hcov : U = ⨆ i : s, (i.1 : T.Opens) := by
    simpa only [iSup_subtype] using heq
  exact T.mk_sections_le_of_eq_iSup hcov T.aleph0_le_size fun i => T.mk_sections_le_size i.1

namespace Scheme.Hom

/-- For a quasi-compact and quasi-separated morphism of schemes `f : X ⟶ Y`, the size of the
relative normalization of `Y` in `X` is at most `max (size X) (size Y)`. -/
theorem size_normalization_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    f.normalization.size ≤ max X.size Y.size := by
  have : Nonempty Y.AffineZariskiSite := ⟨⟨⊥, isAffineOpen_bot Y⟩⟩
  have hcov : ⨆ U : Y.AffineZariskiSite, f.fromNormalization ⁻¹ᵁ U.1 = ⊤ := by
    convert f.normalizationOpenCover.iSup_opensRange using 1
    congr 1
    funext U
    exact f.fromNormalization_preimage U
  refine (Scheme.size_le_of_iSup_eq_top
    (fun U : Y.AffineZariskiSite => f.fromNormalization ⁻¹ᵁ U.1) hcov).trans
    (max_le (Y.mk_affineOpens_le_size.trans (le_max_right _ _)) (ciSup_le' fun U => ?_))
  have hV : IsAffineOpen (f.fromNormalization ⁻¹ᵁ U.1) := U.2.preimage f.fromNormalization
  have : IsAffine (f.fromNormalization ⁻¹ᵁ U.1).toScheme := hV
  let _ : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := (f.app U.1).hom.toAlgebra
  have hΓ : #Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U.1) ≤ X.size :=
    calc #Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U.1)
        = #(integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) :=
          mk_congr (f.normalizationObjIso U.2).commRingCatIsoToRingEquiv.toEquiv
      _ ≤ #Γ(X, f ⁻¹ᵁ U.1) := mk_le_of_injective Subtype.val_injective
      _ ≤ X.size := X.mk_sections_le_size_of_isCompact _ (f.isCompact_preimage U.2.isCompact)
  calc ((f.fromNormalization ⁻¹ᵁ U.1 : f.normalization.Opens) : Scheme.{u}).size
      = max ℵ₀ #Γ((f.fromNormalization ⁻¹ᵁ U.1).toScheme, ⊤) := Scheme.size_of_isAffine _
    _ = max ℵ₀ #Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U.1) := by
        rw [Scheme.mk_sections_coe_opens]
    _ ≤ X.size := max_le X.aleph0_le_size hΓ
    _ ≤ max X.size Y.size := le_max_left _ _

end Scheme.Hom

end AlgebraicGeometry

end
