/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/Inertia.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.TwoFibreProductOver
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The inertia of a stack

Let `(𝒞, J)` be a site, let `p : 𝒮 ⥤ 𝒞` and `p' : 𝒮' ⥤ 𝒞` be stacks over `𝒞` and let
`F : 𝒮 ⥤ 𝒮'` be a 1-morphism of stacks over `𝒞`. This file records facts about the
relative inertia `I_{𝒮/𝒮'} = CategoryTheory.RelativeInertia F` and the absolute inertia
`I_𝒮 = CategoryTheory.AbsoluteInertia p`, which is the case `𝒮' = 𝒞`, `F = p`, `p' = 𝟭 𝒞` of
the relative one.

* the fibredness of the inertia, and the fibres of the inertia are groupoids resp. thin as soon as
  those of `𝒮` are, which together with the stack condition give Stacks 036Y;
* for a stack in groupoids `𝒮`, the forgetful 1-morphism `π : I_𝒮 ⥤ 𝒮` is an equivalence if
  and only if `𝒮` is a stack in setoids (Stacks 04ZM).

## Implementation notes

Stacks 036Y itself is proved in
`StacksFrontier.CategoryTheory.FiberedCategory.RelativeInertiaIsStack`
(`CategoryTheory.RelativeInertia.isStack_of_isStack`,
`CategoryTheory.RelativeInertia.isStack_and_fiber_isGroupoid_of_isStack`,
`CategoryTheory.RelativeInertia.isStackInSetoids_of_isStackInSetoids`), which imports this file.
The three lemmas `RelativeInertia.isStack`, `.isStack_and_fiber_isGroupoid` and
`.isStackInSetoids` here are conditional forms: they assemble the stack condition on the relative
inertia from its descent conditions, given as hypotheses, and add the groupoid resp. thin fibres.
The proof of Stacks 036Y uses only the fibre lemmas `RelativeInertia.fiber_isGroupoid` and
`RelativeInertia.fiber_isThin` from this file.

Stacks 04ZM is proved in full, and in a form slightly stronger than the source: `π` is not
only an equivalence of categories but an isomorphism of categories over `𝒞`, the neutral
section `x ↦ (x, 𝟙)` being a strict two-sided inverse.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
  {𝒮' : Type u₃} [Category.{v₃} 𝒮']

namespace Functor

/-- Every morphism of `𝒞` is strongly cartesian for the identity functor: `𝒞` is fibred over
itself with discrete fibres. -/
@[sga "1 VI 5.2" "more general"]
lemma isStronglyCartesian_id {R T : 𝒞} (f : R ⟶ T) {a b : 𝒞} (φ : a ⟶ b)
    (h : (𝟭 𝒞).IsHomLift f φ) : (𝟭 𝒞).IsStronglyCartesian f φ := by
  have := h
  obtain rfl : a = R := IsHomLift.domain_eq (𝟭 𝒞) f φ
  obtain rfl : b = T := IsHomLift.codomain_eq (𝟭 𝒞) f φ
  obtain rfl : f = φ := by simpa using (IsHomLift.fac' (𝟭 𝒞) f φ).symm
  refine ⟨fun {a'} g φ' hφ' => ?_⟩
  have := hφ'
  have hg : (𝟭 𝒞).IsHomLift g g := by simpa using IsHomLift.map (p := 𝟭 𝒞) g
  obtain rfl : φ' = g ≫ f := by simpa using IsHomLift.fac' (𝟭 𝒞) (g ≫ f) φ'
  refine ⟨g, ⟨hg, rfl⟩, ?_⟩
  rintro χ ⟨hχ, -⟩
  have := hχ
  simpa using IsHomLift.fac' (𝟭 𝒞) g χ

/-- The structure functor `p : 𝒮 ⥤ 𝒞` of a category over `𝒞` is a 1-morphism of fibred
categories from `p` to `𝒞` fibred over itself. -/
lemma isFibredOneMorphism_id (p : 𝒮 ⥤ 𝒞) : p.IsFibredOneMorphism (𝟭 𝒞) p where
  comp_eq := rfl
  map_isStronglyCartesian := by
    intro _ _ f _ _ φ hφ
    have := hφ.toIsHomLift
    exact isStronglyCartesian_id f (p.map φ)
      (isHomLift_map_of_comp_eq (p := p) (q := 𝟭 𝒞) (G := p) rfl f φ)

end Functor

end CategoryTheory
