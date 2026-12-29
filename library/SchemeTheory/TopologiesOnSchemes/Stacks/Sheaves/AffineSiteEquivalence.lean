/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Sheaves/AffineSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp

/-!
# The affine subcategory is a dense subsite of the associated site (Stacks 0H0B)

Let `p : 𝒳 ⥤ (Sch/S)_{fppf}` be a category fibred in groupoids and let `𝒳_{affine}` be its
affine subcategory (Stacks 0H0A). Stacks 0H0B says that the inclusion
`𝒳_{affine, τ} ⟶ 𝒳_τ` is a special cocontinuous functor, hence induces an equivalence of sheaf
topoi, for each of the five standard topologies `τ`.

The statement proved here is the general one: nothing about the particular topology is used
beyond the corresponding fact one level down, that the inclusion of the big affine category
over `S` into the big fppf category over `S` is a dense subsite for the topologies in question.
Given that, the affine inclusion of `𝒳` is special cocontinuous for the inherited topologies.
The five cases of the source are instances of this; the fppf one is stated separately.

## Main results

* `CategoryTheory.Functor.inheritedTopology_id`,
  `CategoryTheory.Functor.mem_inheritedTopology_iff_functorPushforward` and
  `CategoryTheory.Functor.isDenseSubsite_inheritedTopology`: the general facts about inherited
  topologies that the proof rests on.

## Implementation notes

Cocontinuity of the affine inclusion for the inherited topologies is automatic once the
dense-subsite property holds, so the whole content is the dense-subsite property, and that in
turn reduces by `CategoryTheory.Functor.mem_inheritedTopology_iff_functorPushforward` to the
dense-subsite property one level down: a sieve of `𝒳_{affine}` is covering for the inherited
topology exactly when its pushforward to the big affine category is covering, and pushing
forward to the big fppf category over `S` commutes with the two routes because
`inclusion ⋙ p = toAffine ⋙ j` on the nose.

Cover density is the one place where fibredness in groupoids is used twice: the cover-by-image
sieve of `j` is covering downstairs, its cocontinuous lift is covering upstairs, and each of
its arrows is refined by an arrow out of an affine object, obtained by lifting the base
morphism and then filling in with the strongly cartesian property.

`CategoryTheory.Functor.inheritedTopology_id` is the equality of which
`AlgebraicGeometry.FibredSite.identity_inheritedTopology_le` is one inequality, for the
topologies `AlgebraicGeometry.BigFppfOver.baseOverTopology`.

## References

* [Stacks Project, Tag 0H0B](https://stacks.math.columbia.edu/tag/0H0B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-- The topology a category inherits from one of its own topologies along the identity functor
is that topology. -/
theorem inheritedTopology_id {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) :
    (𝟭 C).inheritedTopology J = J := by
  have hidPre : inheritedPrecoverage (𝟭 C) J.toPrecoverage = J.toPrecoverage := by
    ext X R
    exact ⟨fun hR => by simpa using hR.2,
      fun hR => ⟨fun {Y} g _ => isFiberedInGroupoids_id.isStronglyCartesian g, by simpa using hR⟩⟩
  change (inheritedPrecoverage (𝟭 C) J.toPrecoverage).toGrothendieck = J
  rw [hidPre]
  refine le_antisymm (GrothendieckTopology.toGrothendieck_toPrecoverage_le J) ?_
  intro X R hR
  have hR' : (R : Presieve X) ∈ J.toPrecoverage X := by
    change Sieve.generate (R : Presieve X) ∈ J X
    simpa using hR
  simpa using Precoverage.generate_mem_toGrothendieck (J := J.toPrecoverage) hR'

/-- For a category fibred in groupoids, the structure functor is continuous and cocontinuous for
the inherited topology and the original one. -/
private theorem isContinuous_and_isCocontinuous_inheritedTopology_of_isFiberedInGroupoids
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂} [Category.{v₂} Y] (p : Y ⥤ C) [HasPullbacks C]
    (J : GrothendieckTopology C) (hp : p.IsFiberedInGroupoids) :
    p.IsContinuous (p.inheritedTopology J) J ∧ p.IsCocontinuous (p.inheritedTopology J) J := by
  let : p.IsFibered := hp.isFibered
  let : (𝟭 C).IsFibered := isFiberedInGroupoids_id.isFibered
  have hpair := (isFibredOneMorphism_id p).isContinuous_and_isCocontinuous_inheritedTopology J
  rwa [inheritedTopology_id J] at hpair

/-- In a category fibred in groupoids, a morphism whose image factors through the image of
`g` factors through `g`. -/
private theorem exists_comp_eq_of_isFiberedInGroupoids {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} [Category.{v₂} Y] {p : Y ⥤ C} (hp : p.IsFiberedInGroupoids) {a b c : Y}
    (g : b ⟶ c) (f : a ⟶ c) (χ : p.obj a ⟶ p.obj b) (h : p.map f = χ ≫ p.map g) :
    ∃ θ : a ⟶ b, θ ≫ g = f := by
  have := hp.isStronglyCartesian g
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ := IsStronglyCartesian.universal_property p (p.map g) g χ (p.map f) h f
  exact ⟨θ, hθ⟩

/-- For a category fibred in groupoids, a sieve is covering for the inherited topology exactly
when its pushforward is covering for the original one. -/
theorem mem_inheritedTopology_iff_functorPushforward {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} [Category.{v₂} Y] (p : Y ⥤ C) [HasPullbacks C]
    (J : GrothendieckTopology C) (hp : p.IsFiberedInGroupoids) {x : Y} (R : Sieve x) :
    R ∈ p.inheritedTopology J x ↔ R.functorPushforward p ∈ J (p.obj x) := by
  obtain ⟨hcont, hco⟩ :=
    isContinuous_and_isCocontinuous_inheritedTopology_of_isFiberedInGroupoids p J hp
  have : p.IsContinuous (p.inheritedTopology J) J := hcont
  refine ⟨fun hR => (CoverPreserving.of_isContinuous p (p.inheritedTopology J) J).cover_preserve
    hR, fun hR => ?_⟩
  have hpb : (R.functorPushforward p).functorPullback p ∈ p.inheritedTopology J x :=
    hco.cover_lift hR
  refine (p.inheritedTopology J).superset_covering ?_ hpb
  intro y f hf
  obtain ⟨z, g, χ, hg, hfac⟩ := hf
  obtain ⟨θ, hθ⟩ := exists_comp_eq_of_isFiberedInGroupoids hp g f χ hfac
  rw [← hθ]
  exact R.downward_closed hg θ

end CategoryTheory.Functor

end
