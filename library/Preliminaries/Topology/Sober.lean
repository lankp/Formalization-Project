/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Sober
public import Preliminaries.Tags.Attribute

/-!
# Generic points of irreducible components

The generic point of an irreducible component of a topological space lies in no other irreducible
component.

## Main results

* `IsGenericPoint.eq_of_mem_irreducibleComponents`: an irreducible component that contains the
  generic point of another one is equal to it.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Remark 2.3.
-/

public section

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), generic points: the generic point of an
irreducible component of a topological space lies in no other irreducible component.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. [...] Note that the
generic point of an irreducible component lies in no other irreducible component."

It holds for every topological space. -/
@[paper Lan26k "rmk:equidimensional_schemes" "(generic points)"]
theorem IsGenericPoint.eq_of_mem_irreducibleComponents {T : Type*} [TopologicalSpace T] {x : T}
    {Z W : Set T} (hx : IsGenericPoint x Z) (hZ : Z ∈ irreducibleComponents T)
    (hW : W ∈ irreducibleComponents T) (hxW : x ∈ W) : W = Z :=
  (hZ.eq_of_subset hW.1
    ((hx.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents W hW)).1 hxW)).symm
