/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ConstructibleAssociatedPointsLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.PropertiesOfSchemes.Constructible
public import Preliminaries.Topology.Constructible.InConstructible
public import Preliminaries.Topology.Noetherian.ConstructibleDichotomy
public import SchemeTheory.MoreOnMorphisms.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The locus where the associated points of a fibre lie in an open subscheme

Let `f : X ⟶ Y` be a morphism of schemes, let `F` be an `𝒪_X`-module and let `U ⊆ X` be an
open subscheme. This file studies the subset

`E = {y : Y | Ass(F_y) ⊆ U_y}`

of the base, where `F_y` is the pullback of `F` to the scheme-theoretic fibre `X_y` and `U_y`
is the inverse image of `U` in that fibre. Two independent halves of the argument that `E` is
locally constructible are provided.

The first half is a description of `E`: its complement is exactly the image under `f` of the
part of the relative assassin `Ass_{X/Y}(F)` lying outside `U`. So `E` is locally constructible
precisely when that image is, which is the form in which Chevalley-type theorems apply.

The second half is the topological criterion that the Stacks proof applies to `E` once the base
has been reduced to a Noetherian scheme: a subset of a locally Noetherian scheme is locally
constructible as soon as, on every irreducible closed subset `Z`, it either contains a nonempty
open of `Z` or is avoided by one. The hypothesis is phrased a second time in terms of the
generic point of `Z`, which is the shape in which the spreading-out lemmas (Stacks 05KN and
05KP) deliver it.

## Main results

* `Topology.isConstructible_of_open_dichotomy` and
  `Topology.isConstructible_preimage_val_of_open_dichotomy`: the dichotomy criterion on a
  Noetherian space, and on a Noetherian open subspace of an arbitrary space.
* `DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin`: a point of a fibre is
  associated to the restricted module exactly when its image lies in the relative assassin.

## Implementation notes

The dichotomy itself is Stacks tag 053Z,
`constructible_iff_dichotomy_irreducible_closed`, which is stated for the explicit
finite-union predicate `IsConstructibleSet`; `isConstructible_of_isConstructibleSet` is the
bridge to Mathlib's Boolean-algebra definition, and needs no hypothesis on the space.

The passage from a Noetherian space to a locally Noetherian scheme uses irreducibility twice:
an irreducible closed subset `Z'` of an open `U` is replaced by its closure `Z` in the ambient
space, and a nonempty open of `Z` automatically meets the dense subset `Z'`.

The hypothesis of the generic-point form is split into two implications rather than stated as a
disjunction, so that the two spreading-out lemmas can be supplied independently.

## References

* [Stacks Project, Tag 053Z](https://stacks.math.columbia.edu/tag/053Z)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
* [Stacks Project, Tag 05KR](https://stacks.math.columbia.edu/tag/05KR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped Set.Notation

universe u

section GeneralTopology

variable {X : Type*} [TopologicalSpace X]

namespace Topology

/-- **Stacks 053Z, applied form.** On a Noetherian space a subset `E` is constructible as soon
as every irreducible closed `Z` carries a nonempty open subset either contained in `E` or
disjoint from `E`. -/
theorem isConstructible_of_open_dichotomy [NoetherianSpace X] {E : Set X}
    (h : ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
      (∃ V : Set X, IsOpen V ∧ (V ∩ Z).Nonempty ∧ V ∩ Z ⊆ E) ∨
      (∃ V : Set X, IsOpen V ∧ (V ∩ Z).Nonempty ∧ Disjoint (V ∩ Z) E)) :
    IsConstructible E := by
  refine isConstructible_of_isConstructibleSet
    ((constructible_iff_dichotomy_irreducible_closed E).2 fun Z hZ hZc => ?_)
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

/-- A point of the scheme-theoretic fibre over `y` is associated to the restriction of `F` to
that fibre exactly when its image in `X` lies in the relative assassin `Ass_{X/Y}(F)`.

The nontrivial direction uses that a point of `X` lies over at most one point of `Y`, so the
fibre witnessing membership in the relative assassin is the fibre over `y` itself. -/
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
