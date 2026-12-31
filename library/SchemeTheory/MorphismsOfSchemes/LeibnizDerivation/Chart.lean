/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeibnizDerivation/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Factorization
public import Preliminaries.SetTheory.Pullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The diagonal over an affine open

Let `f : X ⟶ S` be a morphism of schemes and `U` an open of `X`. The diagonal restricts to a
morphism from `U` to the open `p₁⁻¹U ⊓ p₂⁻¹U` of `X ×_S X`. If `U` is affine and lies over an affine
open of `S`, this is a closed immersion of affine schemes.

## Main definitions

* `DCAG.LeibnizDerivation.ambientChart`: the open `p₁⁻¹U ⊓ p₂⁻¹U`.
* `DCAG.LeibnizDerivation.diagRes`, `DCAG.LeibnizDerivation.fstRes`: the restrictions of the
  diagonal and of the first projection.

## Main results

* `DCAG.LeibnizDerivation.diagonal_preimage_ambientChart`: the preimage of `p₁⁻¹U ⊓ p₂⁻¹U` under the
  diagonal is `U`.
* `DCAG.LeibnizDerivation.isAffineOpen_ambientChart`: the open is affine.
* `DCAG.LeibnizDerivation.isClosedImmersion_diagRes`: the restricted diagonal is a closed immersion.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.LeibnizDerivation

section DiagChart

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)

/-- For an open `U` of `X`, the open `p₁⁻¹U ⊓ p₂⁻¹U` of `X ×_S X`. -/
noncomputable def ambientChart : (Limits.pullback f f).Opens :=
  pullback.fst f f ⁻¹ᵁ U ⊓ pullback.snd f f ⁻¹ᵁ U

/-- The restriction of `ambientChart f U` to `Δ.coborderRange` is `chart f U`. -/
theorem coborderRange_ι_preimage_ambientChart :
    (pullback.diagonal f).coborderRange.ι ⁻¹ᵁ ambientChart f U = chart f U := rfl

/-- The preimage of `ambientChart f U` under the diagonal is `U`. -/
theorem diagonal_preimage_ambientChart :
    pullback.diagonal f ⁻¹ᵁ ambientChart f U = U := by
  have h₁ : pullback.diagonal f ⁻¹ᵁ (pullback.fst f f ⁻¹ᵁ U) = U :=
    congrArg (fun m : X ⟶ X ↦ m ⁻¹ᵁ U) (pullback.diagonal_fst f)
  have h₂ : pullback.diagonal f ⁻¹ᵁ (pullback.snd f f ⁻¹ᵁ U) = U :=
    congrArg (fun m : X ⟶ X ↦ m ⁻¹ᵁ U) (pullback.diagonal_snd f)
  rw [ambientChart, Scheme.Hom.preimage_inf, h₁, h₂, inf_idem]

/-- The open `U` is contained in the preimage of `ambientChart f U` under the diagonal. -/
theorem le_diagonal_preimage_ambientChart : U ≤ pullback.diagonal f ⁻¹ᵁ ambientChart f U :=
  (diagonal_preimage_ambientChart f U).ge

/-- The open `ambientChart f U` is contained in the preimage of `U` under the first projection. -/
theorem ambientChart_le_fst_preimage : ambientChart f U ≤ pullback.fst f f ⁻¹ᵁ U :=
  inf_le_left

/-- The open `ambientChart f U` is contained in the preimage of `U` under the second projection. -/
theorem ambientChart_le_snd_preimage : ambientChart f U ≤ pullback.snd f f ⁻¹ᵁ U :=
  inf_le_right

/-- The restriction `U ⟶ ambientChart f U` of the diagonal. -/
noncomputable def diagRes : U.toScheme ⟶ (ambientChart f U).toScheme :=
  (pullback.diagonal f).resLE (ambientChart f U) U (le_diagonal_preimage_ambientChart f U)

/-- The restriction `ambientChart f U ⟶ U` of the first projection. -/
noncomputable def fstRes : (ambientChart f U).toScheme ⟶ U.toScheme :=
  (pullback.fst f f).resLE U (ambientChart f U) (ambientChart_le_fst_preimage f U)

/-- The restricted diagonal commutes with the inclusions in `X` and `X ×_S X`. -/
theorem diagRes_comp_ι :
    diagRes f U ≫ (ambientChart f U).ι = U.ι ≫ pullback.diagonal f :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The restricted first projection commutes with the inclusions in `X ×_S X` and `X`. -/
theorem fstRes_comp_ι :
    fstRes f U ≫ U.ι = (ambientChart f U).ι ≫ pullback.fst f f :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The restricted first projection is a retraction of the restricted diagonal. -/
theorem diagRes_comp_fstRes : diagRes f U ≫ fstRes f U = 𝟙 U.toScheme := by
  rw [← cancel_mono U.ι, Category.assoc, fstRes_comp_ι, ← Category.assoc, diagRes_comp_ι,
    Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.id_comp]

/-- The restricted diagonal is surjective on global sections. -/
theorem surjective_diagRes_appTop : Function.Surjective (diagRes f U).appTop := by
  intro x
  refine ⟨(fstRes f U).appTop x, ?_⟩
  have h := congrArg Scheme.Hom.appTop (diagRes_comp_fstRes f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  exact congr($h x)

/-- If `U` is affine and lies over an affine open `V` of `S`, then `ambientChart f U` is affine. -/
theorem isAffineOpen_ambientChart {V : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) : IsAffineOpen (ambientChart f U) :=
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  AlgebraicGeometry.isAffineOpen_inf_preimage f f hUV hUV

/-- If `U` is affine and lies over an affine open `V` of `S`, then the restricted diagonal is a
closed immersion. -/
theorem isClosedImmersion_diagRes {V : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) : IsClosedImmersion (diagRes f U) :=
  have : IsAffine U.toScheme := hU
  have : IsAffine (ambientChart f U).toScheme := isAffineOpen_ambientChart f U hV hU hUV
  IsClosedImmersion.of_surjective_of_isAffine _ (surjective_diagRes_appTop f U)

end DiagChart

end DCAG.LeibnizDerivation
