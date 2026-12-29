/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomotopyCategory/QuasiIsoAlongExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Localization

/-!
# Quasi-isomorphisms in the homotopy category along a functor preserving homology

An additive functor `F` which preserves homology acts on homotopy categories of complexes of a
fixed shape, and that action carries quasi-isomorphisms to quasi-isomorphisms. If `F` moreover
reflects isomorphisms — as an equivalence does — the converse holds, so the class of
quasi-isomorphisms of the source is the inverse image of the class of quasi-isomorphisms of the
target.

## Main results

* `CategoryTheory.Functor.quasiIso_mapHomotopyCategory_map`: the action on homotopy categories
  of an additive functor preserving homology carries `HomotopyCategory.quasiIso` into
  `HomotopyCategory.quasiIso`.

## Implementation notes

The statements are reduced to the corresponding ones for complexes,
`HomologicalComplex.quasiIso_map_of_preservesHomology` and
`HomologicalComplex.quasiIso_map_iff_of_preservesHomology`, by replacing a morphism of the
homotopy category by the chosen representative `CategoryTheory.HomotopyCategory.quotient_map_out`
of its homotopy class, along which the action on homotopy categories is the action on complexes.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {V : Type u₁} {W : Type u₂} [Category.{v₁} V] [Category.{v₂} W]
  [Preadditive V] [Preadditive W] [CategoryWithHomology V] [CategoryWithHomology W]
  {ι : Type*} (c : ComplexShape ι) (F : V ⥤ W) [F.Additive] [F.PreservesHomology]

/-- A morphism of the homotopy category is a quasi-isomorphism exactly when the chosen
representative of its homotopy class is one. -/
private lemma mem_quasiIso_iff_out {X Y : HomotopyCategory V c} (f : X ⟶ Y) :
    HomotopyCategory.quasiIso V c f ↔ HomologicalComplex.quasiIso V c f.out := by
  conv_lhs => rw [← HomotopyCategory.quotient_map_out f]
  exact HomotopyCategory.quotient_map_mem_quasiIso_iff _

omit [CategoryWithHomology V] [CategoryWithHomology W] [F.PreservesHomology] in
/-- The action on homotopy categories of an additive functor is the action on complexes of the
chosen representative of a homotopy class. -/
private lemma mapHomotopyCategory_map_eq_quotient_map_out {X Y : HomotopyCategory V c}
    (f : X ⟶ Y) :
    (F.mapHomotopyCategory c).map f =
      (HomotopyCategory.quotient W c).map ((F.mapHomologicalComplex c).map f.out) := by
  conv_lhs => rw [← HomotopyCategory.quotient_map_out f]
  exact Functor.mapHomotopyCategory_map F f.out

/-- **An additive functor preserving homology carries quasi-isomorphisms of the homotopy
category to quasi-isomorphisms.** -/
lemma quasiIso_mapHomotopyCategory_map {X Y : HomotopyCategory V c} (f : X ⟶ Y)
    (hf : HomotopyCategory.quasiIso V c f) :
    HomotopyCategory.quasiIso W c ((F.mapHomotopyCategory c).map f) := by
  rw [mem_quasiIso_iff_out c f, HomologicalComplex.mem_quasiIso_iff] at hf
  rw [mapHomotopyCategory_map_eq_quotient_map_out c F f]
  refine (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr ?_
  rw [HomologicalComplex.mem_quasiIso_iff]
  have : QuasiIso f.out := hf
  infer_instance

end CategoryTheory.Functor

end
