/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Gerbe/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.NormNum.Parity
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Data.NNRat.Floor
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Sheaves.Init

public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute

/-! # Being a gerbe is invariant under equivalence over the base

Stacks 06P0 says that two categories over a site `𝒞` that are equivalent *as categories over
`𝒞`* are gerbes over `𝒞` at the same time. The notion of equivalence at play is the one of the
2-category of categories over `𝒞`: the quasi-inverse is again a 1-morphism over `𝒞` and the
unit and counit are vertical. That is `CategoryTheory.Functor.IsEquivalenceOver`, from the
factorization lemma Stacks 06N7; a mere equivalence of the underlying categories does not
suffice, since the inclusion of a one-object skeleton of an indiscrete groupoid `𝒞` into `𝒞`
is an equivalence over `𝒞` in that weaker sense while failing to be fibred in groupoids.

This file proves the invariance of the weaker notion `CategoryTheory.IsGerbeOver J q F`,
relatively to an arbitrary base `q : 𝒴 ⥤ 𝒞`. As `isGerbeOver_id_iff` records,
`IsGerbeOver J (𝟭 𝒞) p` unfolds to the three conditions of Stacks 06NZ with "stack in groupoids"
weakened to "fibred in groupoids", so that invariance alone does not give Stacks 06P0. Stacks 06P0
itself, for `CategoryTheory.Functor.IsGerbe`, is
`CategoryTheory.Functor.isGerbe_iff_of_isEquivalenceOver` in
`StacksFrontier/CategoryTheory/Sites/Gerbe/EquivalenceStack.lean`, which adds the stack clause.
-/

@[expose] public section

namespace CategoryTheory

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒳' : Type u₄} [Category.{v₄} 𝒳']

variable {p : 𝒳 ⥤ 𝒞} {r : 𝒳' ⥤ 𝒞} {a : 𝒳 ⥤ 𝒳'}

/-- The identity functor exhibits `𝒞` as fibred in groupoids over itself: a base morphism is
its own unique lift. -/
lemma isFiberedInGroupoids_id : (𝟭 𝒞).IsFiberedInGroupoids where
  exists_lift := by
    rintro V U f x rfl
    exact ⟨V, f, IsHomLift.map (p := 𝟭 𝒞) f⟩
  unique_lift := fun φ ψ f hf => ⟨f, ⟨rfl, hf⟩, fun _ hχ => hχ.1⟩

end Functor

end CategoryTheory
