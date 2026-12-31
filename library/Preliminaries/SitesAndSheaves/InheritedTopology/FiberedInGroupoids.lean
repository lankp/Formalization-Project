/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Sheaves/AffineSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Stacks.Sites.Stack.InheritedSite

/-!
# The inherited topology on a category fibred in groupoids

Let `p : 𝒳 ⥤ C` be a category fibred in groupoids over a site. A sieve on `𝒳` is covering for the
inherited topology if and only if its image in `C` generates a covering sieve.

## Main results

* `CategoryTheory.Functor.mem_inheritedTopology_iff_functorPushforward`: this criterion.
* `CategoryTheory.Functor.inheritedTopology_id`: the topology that `C` inherits along its identity
  functor is its own.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe u₁ v₁ u₂ v₂

/-- The topology that a site inherits along its identity functor is its own. -/
theorem inheritedTopology_id {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) :
    (𝟭 C).inheritedTopology J = J := by
  have hidPre : inheritedPrecoverage (𝟭 C) J.toPrecoverage = J.toPrecoverage := by
    ext X R
    exact ⟨fun hR ↦ by simpa using hR.2,
      fun hR ↦ ⟨fun {Y} g _ ↦ isFiberedInGroupoids_id.isStronglyCartesian g, by simpa using hR⟩⟩
  change (inheritedPrecoverage (𝟭 C) J.toPrecoverage).toGrothendieck = J
  rw [hidPre]
  refine le_antisymm (GrothendieckTopology.toGrothendieck_toPrecoverage_le J) ?_
  intro X R hR
  have hR' : (R : Presieve X) ∈ J.toPrecoverage X := by
    change Sieve.generate (R : Presieve X) ∈ J X
    simpa using hR
  simpa using Precoverage.generate_mem_toGrothendieck (J := J.toPrecoverage) hR'

/-- A functor fibred in groupoids is continuous and cocontinuous for the inherited topology. -/
private theorem isContinuous_and_isCocontinuous_inheritedTopology_of_isFiberedInGroupoids
    {C : Type u₁} [Category.{v₁} C] {Y : Type u₂} [Category.{v₂} Y] (p : Y ⥤ C) [HasPullbacks C]
    (J : GrothendieckTopology C) (hp : p.IsFiberedInGroupoids) :
    p.IsContinuous (p.inheritedTopology J) J ∧ p.IsCocontinuous (p.inheritedTopology J) J := by
  let : p.IsFibered := hp.isFibered
  let : (𝟭 C).IsFibered := isFiberedInGroupoids_id.isFibered
  have hpair := (isFibredOneMorphism_id p).isContinuous_and_isCocontinuous_inheritedTopology J
  rwa [inheritedTopology_id J] at hpair

/-- In a category fibred in groupoids, a morphism factors through `g` if its image factors through
the image of `g`. -/
private theorem exists_comp_eq_of_isFiberedInGroupoids {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} [Category.{v₂} Y] {p : Y ⥤ C} (hp : p.IsFiberedInGroupoids) {a b c : Y}
    (g : b ⟶ c) (f : a ⟶ c) (χ : p.obj a ⟶ p.obj b) (h : p.map f = χ ≫ p.map g) :
    ∃ θ : a ⟶ b, θ ≫ g = f := by
  have := hp.isStronglyCartesian g
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ := IsStronglyCartesian.universal_property p (p.map g) g χ (p.map f) h f
  exact ⟨θ, hθ⟩

/-- In a category fibred in groupoids over a site, a sieve is covering for the inherited topology if
and only if its image generates a covering sieve. -/
theorem mem_inheritedTopology_iff_functorPushforward {C : Type u₁} [Category.{v₁} C]
    {Y : Type u₂} [Category.{v₂} Y] (p : Y ⥤ C) [HasPullbacks C]
    (J : GrothendieckTopology C) (hp : p.IsFiberedInGroupoids) {x : Y} (R : Sieve x) :
    R ∈ p.inheritedTopology J x ↔ R.functorPushforward p ∈ J (p.obj x) := by
  obtain ⟨hcont, hco⟩ :=
    isContinuous_and_isCocontinuous_inheritedTopology_of_isFiberedInGroupoids p J hp
  have : p.IsContinuous (p.inheritedTopology J) J := hcont
  refine ⟨fun hR ↦ (CoverPreserving.of_isContinuous p (p.inheritedTopology J) J).cover_preserve
    hR, fun hR ↦ ?_⟩
  refine (p.inheritedTopology J).superset_covering ?_ (hco.cover_lift hR)
  intro y f hf
  obtain ⟨z, g, χ, hg, hfac⟩ := hf
  obtain ⟨θ, hθ⟩ := exists_comp_eq_of_isFiberedInGroupoids hp g f χ hfac
  exact hθ ▸ R.downward_closed hg θ

end CategoryTheory.Functor
