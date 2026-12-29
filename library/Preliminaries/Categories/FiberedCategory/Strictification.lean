/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/Strictification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.Categories.FiberedInGroupoidsEquiv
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
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.EffectiveEpi.Comp

public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedInGroupoids.Split
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Every fibred category is equivalent to a split one (Stacks 004A, 02XY)

Let `p : 𝒳 ⥤ 𝒞` be a fibred category. Stacks 004A says that there is a contravariant functor
`F : 𝒞 ⥤ Cat` — an honest functor into the 2-category of categories, not merely a pseudofunctor —
such that `𝒳` is equivalent to `𝒮_F` (Stacks 02XV) in the 2-category of fibred categories over
`𝒞`; in other words every fibred category is equivalent to a split one. Stacks 02XY is the same
statement for a category fibred in groupoids, with `F : 𝒞ᵒᵖ ⥤ Grpd`.

The construction is the source's. Fix the cleaving that `CategoryTheory.Functor.IsPreFibered`
provides, so that every `f : V ⟶ U` and every `x` of the fibre `𝒳_U` have a chosen pullback
`f^* x` (`CategoryTheory.Functor.pullbackFiber`). The split model `𝒮'` has as objects the pairs
`(x, f : V ⟶ U)` and as morphisms `(x₁, f₁) ⟶ (x₂, f₂)` the pairs `(g, φ)` with
`φ : f₁^* x₁ ⟶ f₂^* x₂` lying over `g`; the pullback functors `g^*(x, f) = (x, f ∘ g)` satisfy
`g₁^* ∘ g₂^* = (g₂ ∘ g₁)^*` on the nose, which is what makes `𝒮'` split. Here `𝒮'` is presented
through its fibres: `CategoryTheory.Functor.SplitFiber p V` is the fibre of `𝒮'` over `V`, the
pullback functors assemble into a functor `CategoryTheory.Functor.splitPresheaf p : 𝒞ᵒᵖ ⥤ Cat`,
and `𝒮'` is recovered as the Grothendieck construction `𝒮_F` of that functor, i.e. as
`CategoryTheory.presheafOfCategories (splitPresheaf p)`. The comparison functor
`CategoryTheory.Functor.toSplit` is the source's `𝒮 → 𝒮'`, `x ↦ (x, id_{p(x)})`.

## Implementation notes

**The notion of equivalence used.** The source asks for an equivalence *in the 2-category of
fibred categories over `𝒞`*, and its proof is explicit that one must check that `𝒮 → 𝒮'` "maps
strongly cartesian morphisms to strongly cartesian morphisms". Accordingly
`CategoryTheory.Functor.IsFibredEquivalenceOver` asks for a 1-morphism of fibred categories
over `𝒞` in the sense of Stacks 4.33.9 (2), that is
`CategoryTheory.Functor.IsFibredOneMorphism`, admitting a 1-morphism of fibred categories in
the other direction together with unit and counit natural *isomorphisms* whose components are
vertical. None of the three notions already in the repository fits:
`CategoryTheory.IsFibredEquivalence` in `StacksFrontier/CategoryTheory/EquivalenceOver.lean` is
stated with the *weakly* cartesian `IsCartesianFunctorStrict` and its own module docstring says
it is superseded by `IsFibredOneMorphism` and retained only for
`StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/FibreFunctors.lean`;
`DCAG.RepresentableFibered.EquivalenceOver` in
`library/Preliminaries/Categories/FiberedInGroupoids/Representability/Criterion.lean` has the right
shape for the unit and counit but imposes no cartesian condition, because it is used for
categories fibred in groupoids where preservation is automatic; and
`CategoryTheory.BasedCategory.IsoOver` is a strict *isomorphism* over `𝒞`, which is strictly
stronger than what 004A asserts. Verticality of a 2-morphism is expressed with Mathlib's
`CategoryTheory.Functor.IsHomLift` at an identity, which is the same condition as
`CategoryTheory.NatTrans.IsOver` of the superseded file.

**Relation to `Functor.IsSplitFibered` (Stacks 02XW).** 004A asserts an *equivalence*, whereas
`CategoryTheory.Functor.IsSplitFibered` is defined with a strict isomorphism over `𝒞`, so 004A is
not `∃ F, p.IsSplitFibered` for the same `p`: it says that `p` is equivalent over `𝒞` to
`presheafOfCategories F`, which is the category `𝒮_F` of Stacks 02XV that 02XW calls split. The
conclusion is therefore stated with `presheafOfCategories` directly. It is not restated using
`IsSplitFibered` applied to the target, because that predicate ties the universes of `F` to those
of the category being tested: the objects of `SplitFiber p V` live in `max u₁ u₂ v₁` for
`𝒞 : Type u₁` and `𝒳 : Type u₂`, while its morphisms live in `v₂`, and no instantiation of
`IsSplitFibered` has those two universes simultaneously.

**Base change of the chosen pullbacks.** The restriction maps of `SplitFiber` are built from
`CategoryTheory.Functor.pullbackFiberMap` of
`StacksFrontier/CategoryTheory/Sites/Descent/IsStack.lean` — the canonical morphism between the
chosen pullbacks of one object along two morphisms of a slice — rather than from
`CategoryTheory.Functor.pullbackFiberCompIso`; every identity between canonical comparisons
below is then proved from a single factorization through the chosen cartesian lifts, exactly as
`CategoryTheory.Functor.morRestrict` (Stacks 026A) is. `SplitFiber.restrictHom` is the
generalization of `morRestrict` to a pair of objects living over different objects of `𝒞` and
pulled back along different morphisms, which is what the objects of `SplitFiber p V` require.
-/

@[expose] public section

-- As in `StacksFrontier/CategoryTheory/Sites/Descent/IsStack.lean`: the instance arguments of
-- `IsHomLift` and `IsCartesian`, and the identification of a fibre object with its image in `𝒳`,
-- are only found after unfolding the relevant definitions.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory

open Opposite Pseudofunctor Pseudofunctor.CoGrothendieck

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴]

/-! ### Base change of the chosen pullbacks along a morphism of the base

For `f : V ⟶ U` and `g : V' ⟶ V`, the chosen pullback `(g ≫ f)^* x` carries a canonical morphism
to `f^* x` over `g`, namely `CategoryTheory.Functor.pullbackFiberMap` along the morphism `g` of the
slice `𝒞/U` from `g ≫ f` to `f`. This, rather than the composite
`(g ≫ f)^* x ≅ g^* f^* x ⟶ f^* x` through `CategoryTheory.Functor.pullbackFiberCompIso`, is the
form used below: it is characterized directly by a factorization through the chosen cartesian
lifts, which is what every identity between canonical comparisons is proved by. -/

/-! ### The split model of a fibred category

Following the proof of Stacks 004A, the split model `𝒮'` of a fibred category `p : 𝒳 ⥤ 𝒞` has as
objects the pairs `(x, f)` with `f : V ⟶ U` a morphism of `𝒞` and `x` an object of the fibre `𝒳_U`,
its structure functor sends `(x, f : V ⟶ U)` to `V`, and a morphism
`(x₁, f₁ : V₁ ⟶ U₁) ⟶ (x₂, f₂ : V₂ ⟶ U₂)` is a pair `(g : V₁ ⟶ V₂, φ : f₁^* x₁ ⟶ f₂^* x₂)` with
`p(φ) = g`. Here that category is presented, equivalently, as the Grothendieck construction of a
presheaf of categories: `SplitFiber p V` is the fibre of `𝒮'` over `V`, i.e. the pairs `(x, f)`
whose `f` has source `V`, with the *vertical* morphisms between them, and the presheaf structure
is the pullback `g^*(x, f) = (x, f ∘ g)` of the last paragraph of the source's proof. -/

/-! ### The comparison functor `𝒮 ⥤ 𝒮'` and the equivalence -/

section ToSplit

variable (p : 𝒳 ⥤ 𝒞) [p.IsFibered]

/-- The chosen cartesian lift of an identity is an isomorphism. -/
@[sga "1 VI 6.12" "special case"]
instance isIso_pullbackMap_id {T : 𝒞} (y : p.Fiber T) :
    IsIso (IsPreFibered.pullbackMap y.2 (𝟙 T)) := by
  rw [← pullbackFiberIdIso_hom_fac]
  infer_instance

end ToSplit

end Functor

end CategoryTheory
