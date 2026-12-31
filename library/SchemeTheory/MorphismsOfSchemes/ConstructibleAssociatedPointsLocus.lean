/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ConstructibleAssociatedPointsLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.Topology.Noetherian.ConstructibleDichotomy
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.PropertiesOfSchemes.Constructible
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A criterion for constructible sets, and the associated points of a fibre

A subset of a Noetherian space is constructible if every irreducible closed subset `Z` has a
nonempty open subset that is contained in it or disjoint from it. For a morphism of schemes `f : X ⟶
Y` and an `𝒪_X`-module `F`, a point of a fibre is associated to the restriction of `F` to the fibre
if and only if it lies in the relative assassin of `F`.

## Main results

* `Topology.isConstructible_of_open_dichotomy`: the criterion.
* `DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin`: the associated points of a
  fibre.

## References

* [Stacks Project, Tag 053Z](https://stacks.math.columbia.edu/tag/053Z)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped Set.Notation

universe u

section GeneralTopology

variable {X : Type*} [TopologicalSpace X]

namespace Topology

/-- On a Noetherian space a subset `E` is constructible if every irreducible closed `Z` has a
nonempty open subset contained in `E` or disjoint from `E` (Stacks 053Z). -/
theorem isConstructible_of_open_dichotomy [NoetherianSpace X] {E : Set X}
    (h : ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
      (∃ V : Set X, IsOpen V ∧ (V ∩ Z).Nonempty ∧ V ∩ Z ⊆ E) ∨
      (∃ V : Set X, IsOpen V ∧ (V ∩ Z).Nonempty ∧ Disjoint (V ∩ Z) E)) :
    IsConstructible E := by
  refine (isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn E).2 fun Z hZ hZc => ?_
  rcases h Z hZ hZc with ⟨V, hVo, hVne, hVE⟩ | ⟨V, hVo, hVne, hVd⟩
  · exact Or.inl ⟨V, hVo, hVne, fun z hz => ⟨hVE hz, hz.2⟩⟩
  · refine Or.inr fun hd => ?_
    obtain ⟨v, hvV, hvZ⟩ := hVne
    obtain ⟨w, hwV, hwE, hwZ⟩ := mem_closure_iff.1 (hd hvZ) V hVo hvV
    exact Set.disjoint_left.1 hVd ⟨hwV, hwZ⟩ hwE

end Topology

end GeneralTopology

namespace DCAG.Divisors

variable {X Y : Scheme.{u}}

/-- A point of the scheme-theoretic fibre over `y` is associated to the restriction of `F` to that
fibre if and only if its image in `X` lies in the relative assassin `Ass_{X/Y}(F)`. -/
theorem mem_associatedPoints_fiber_iff_mem_relativeAssassin (f : X ⟶ Y) (F : X.Modules) (y : Y)
    (x : f.fiber y) :
    x ∈ associatedPoints ((Scheme.Modules.pullback (f.fiberι y)).obj F) ↔
      f.fiberι y x ∈ relativeAssassin f F := by
  rw [mem_relativeAssassin]
  refine ⟨fun hx => ⟨y, x, hx, rfl⟩, ?_⟩
  rintro ⟨t, z, hz, hxz⟩
  have ht : t = y :=
    (f.apply_fiberι t z).symm.trans ((congrArg f hxz).trans (f.apply_fiberι y x))
  subst t
  exact (f.fiberι y).isEmbedding.injective hxz ▸ hz

end DCAG.Divisors

end
