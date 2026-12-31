/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FromAffineSpace.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPushforwardRelative.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineCrossing.lean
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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.DerivedCategories.DefinedAt

/-!
# Pseudo-coherence of the derived pushforward along a morphism of schemes

Let `i : X ⟶ Y` be a morphism of schemes and let `E` be an object of the derived category of
`X`. This file states that the right derived functor of `i_*` is defined at `E`, with an
`m`-pseudo-coherent value. The definition of relative pseudo-coherence uses this condition for
closed immersions into affine spaces.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The derived pushforward of `E` along `i` is defined and `m`-pseudo-coherent: there are a complex
`K` representing `E` and a cocone which exhibits the value at `K` of the right derived functor of
`K ↦ i_*K`, and whose vertex is `m`-pseudo-coherent. -/
def IsPseudoCoherentFromAfterPushforward {X Y : Scheme.{u}} (i : X ⟶ Y)
    (E : DerivedCategory X.Modules) (m : ℤ) : Prop :=
  let F : CochainComplex X.Modules ℤ ⥤ DerivedCategory Y.Modules :=
    ((Scheme.Modules.pushforward i).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Q
  let W : MorphismProperty (CochainComplex X.Modules ℤ) :=
    HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)
  ∃ K : CochainComplex X.Modules ℤ,
    Nonempty (DerivedCategory.Q.obj K ≅ E) ∧
      ∃ c : Cocone (MorphismProperty.Under.forget W ⊤ K ⋙ Under.forget K ⋙ F),
        F.IsRightDerivedValueAt W K c ∧
          RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) c.pt m

variable {X Y : Scheme.{u}} (i : X ⟶ Y) {E E' : DerivedCategory X.Modules}

/-- The condition holds for an object isomorphic to one for which it holds. -/
theorem IsPseudoCoherentFromAfterPushforward.of_iso {m : ℤ}
    (h : IsPseudoCoherentFromAfterPushforward i E m) (e : E ≅ E') :
    IsPseudoCoherentFromAfterPushforward i E' m := by
  obtain ⟨K, ⟨g⟩, c, hc, hpc⟩ := h
  exact ⟨K, ⟨g ≪≫ e⟩, c, hc, hpc⟩

/-- The condition depends only on the isomorphism class of the object. -/
theorem isPseudoCoherentFromAfterPushforward_iff_of_iso (e : E ≅ E') (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward i E m ↔ IsPseudoCoherentFromAfterPushforward i E' m :=
  ⟨fun h ↦ h.of_iso i e, fun h ↦ h.of_iso i e.symm⟩

/-- The conditions for two equal morphisms are equivalent. -/
theorem isPseudoCoherentFromAfterPushforward_congr {i i' : X ⟶ Y} (h : i = i')
    (E : DerivedCategory X.Modules) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward i E m ↔ IsPseudoCoherentFromAfterPushforward i' E m := by
  rw [h]

end AlgebraicGeometry.Scheme.Modules

end
