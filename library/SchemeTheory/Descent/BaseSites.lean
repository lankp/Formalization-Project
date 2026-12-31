/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BaseSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.ChosenCoverings

/-!
# The big sites on one category of schemes

The Zariski, étale, smooth, syntomic and fppf topologies on the category of schemes of a big fppf
site, and the topologies they induce on a category over it.

## Main definitions

* `AlgebraicGeometry.SiteKind`: the five topologies.
* `AlgebraicGeometry.BigFppfSite.baseTopology`: the topology on the category of schemes.
* `AlgebraicGeometry.BigFppfOver.associatedTopology`: the induced topology on a category over the
  category of schemes over `S`.

## Main results

* `AlgebraicGeometry.BigFppfSite.baseTopology_le_topology`: each of them is coarser than the fppf
  topology.

## References

* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
* [Stacks Project, Tag 06TP](https://stacks.math.columbia.edu/tag/06TP)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry

/-- The five topologies: Zariski, étale, smooth, syntomic, fppf. -/
public inductive SiteKind where
  /-- The Zariski topology. -/
  | zariski
  /-- The étale topology. -/
  | etale
  /-- The smooth topology. -/
  | smooth
  /-- The syntomic topology. -/
  | syntomic
  /-- The fppf topology. -/
  | fppf

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- The precoverage of a class of fppf coverings is coarser than the fppf precoverage. -/
theorem chosenPrecoverage_le_precoverage {P : Covering B.Schemes → Prop}
    (hP : ∀ E, P E → B.IsCovering E) : B.chosenPrecoverage P ≤ B.precoverage := by
  rintro X _ ⟨E, rfl, hE⟩
  exact ⟨E, rfl, hP _ hE⟩

/-- The topology of the given kind on the category of schemes of a big fppf site. -/
def baseTopology : SiteKind → GrothendieckTopology B.Schemes
  | .zariski => B.zariskiTopology
  | .etale => B.etaleTopology
  | .smooth => B.smoothTopology
  | .syntomic => B.syntomicTopology
  | .fppf => B.topology

/-- Each of the five topologies is coarser than the fppf topology. -/
theorem baseTopology_le_topology (τ : SiteKind) : B.baseTopology τ ≤ B.topology := by
  cases τ
  case fppf => exact le_rfl
  all_goals
    exact Precoverage.toGrothendieck_mono (B.chosenPrecoverage_le_precoverage fun _ hE ↦ hE.1)

end BigFppfSite

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The topology of the given kind on the category of schemes over `S`. -/
abbrev baseOverTopology (τ : SiteKind) :
    GrothendieckTopology (BigFppfOver B S hS) :=
  (B.baseTopology τ).over (B.obj hS)

/-- Each of the five topologies on the category of schemes over `S` is coarser than the fppf
topology. -/
theorem baseOverTopology_le_fppf (τ : SiteKind) :
    baseOverTopology B S hS τ ≤ topology B S hS := by
  intro X R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact B.baseTopology_le_topology τ _ hR

/-- The topology of the given kind on a category over the category of schemes over `S`. -/
abbrev associatedTopology {𝒳 : Type v} [Category.{w} 𝒳]
    (p : 𝒳 ⥤ BigFppfOver B S hS) (τ : SiteKind) : GrothendieckTopology 𝒳 :=
  p.inheritedTopology (baseOverTopology B S hS τ)

end BigFppfOver

end AlgebraicGeometry
