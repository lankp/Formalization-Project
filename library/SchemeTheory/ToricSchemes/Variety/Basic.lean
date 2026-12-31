/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.ToricSchemes.Variety.Defs
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Tori and toric varieties: the elements of $k[S]$

## Main results

* `DCAG.Toric.mem_monoidSubalgebra`: the elements of $k[S]$ are those of $k[M]$ with
  support in `S`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

section MonoidSubalgebra

variable (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]

theorem mem_monoidSubalgebra {S : AddSubmonoid M} {f : AddMonoidAlgebra k M} :
    f ∈ monoidSubalgebra k S ↔ (f.coeff.support : Set M) ⊆ S := by
  have key (g : AddMonoidAlgebra k S) : AddMonoidAlgebra.mapDomainAlgHom k k S.subtype g ∈
      AddMonoidAlgebra.supported k k (S : Set M) := by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add g h hg hh => rw [map_add]; exact add_mem hg hh
    | single m a =>
      have h : AddMonoidAlgebra.mapDomainAlgHom k k S.subtype (.single m a) =
          a • .single (m : M) 1 := by simp
      rw [h, AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, m.2, rfl⟩)
  constructor
  · rintro ⟨g, rfl⟩
    exact key g
  · intro h
    have : f ∈ AddMonoidAlgebra.supported k k (S : Set M) := h
    rw [AddMonoidAlgebra.supported_eq_span_single] at this
    refine Submodule.span_le (p := (monoidSubalgebra k S).toSubmodule) |>.2 ?_ this
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨.single ⟨m, hm⟩ 1, by simp⟩

end MonoidSubalgebra

end DCAG.Toric
