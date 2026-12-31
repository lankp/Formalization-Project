/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomotopyCategory/QuasiIsoAlongExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Localization

/-!
# Quasi-isomorphisms of the homotopy category under exact functors

## Main results

* `CategoryTheory.Functor.quasiIso_mapHomotopyCategory_map`: an additive functor that preserves
  homology preserves the quasi-isomorphisms of the homotopy category.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {V : Type u₁} {W : Type u₂} [Category.{v₁} V] [Category.{v₂} W]
  [Preadditive V] [Preadditive W] [CategoryWithHomology V] [CategoryWithHomology W]
  {ι : Type*} (c : ComplexShape ι) (F : V ⥤ W) [F.Additive] [F.PreservesHomology]

/-- An additive functor that preserves homology maps the quasi-isomorphisms of the homotopy category
to quasi-isomorphisms. -/
lemma quasiIso_mapHomotopyCategory_map {X Y : HomotopyCategory V c} (f : X ⟶ Y)
    (hf : HomotopyCategory.quasiIso V c f) :
    HomotopyCategory.quasiIso W c ((F.mapHomotopyCategory c).map f) := by
  have := (HomotopyCategory.quotient_map_mem_quasiIso_iff f.out).1
    (by rwa [HomotopyCategory.quotient_map_out])
  rw [HomologicalComplex.mem_quasiIso_iff] at this
  rw [← HomotopyCategory.quotient_map_out f]
  refine (HomotopyCategory.quotient_map_mem_quasiIso_iff
    ((F.mapHomologicalComplex c).map f.out)).2 ?_
  rw [HomologicalComplex.mem_quasiIso_iff]
  infer_instance

end CategoryTheory.Functor
