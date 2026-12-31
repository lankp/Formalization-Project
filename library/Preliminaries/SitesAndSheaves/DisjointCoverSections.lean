/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/DisjointCoverSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a sheaf over a pairwise disjoint covering family

Let `π i : V i ⟶ B` be a covering family of monomorphisms such that every object with morphisms to
two distinct members over `B` is covered by the empty sieve. Then the sections of a sheaf of sets
over `B` are the families of sections over the `V i`. Fibre products need not exist.

## Main results

* `CategoryTheory.Presieve.IsSheaf.nonempty_obj_of_bot_mem` and
  `CategoryTheory.Presieve.IsSheaf.subsingleton_obj_of_bot_mem`: a sheaf of sets has exactly one
  section over an object covered by the empty sieve.
* `CategoryTheory.Presieve.IsSheaf.existsUnique_section_of_disjoint_arrows`: every family of
  sections over the members of a disjoint covering family glues to a unique section.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v₂ u₂

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {B : C} {I : Type*} {V : I → C}

/-- A sheaf of sets has a section over every object covered by the empty sieve. -/
lemma Presieve.IsSheaf.nonempty_obj_of_bot_mem (J : GrothendieckTopology C) {P : Cᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf J P) {Z : C} (hZ : (⊥ : Sieve Z) ∈ J Z) : Nonempty (P.obj (op Z)) :=
  ⟨(hP ⊥ hZ (fun _ _ hf ↦ hf.elim) (fun _ _ _ _ _ _ _ h₁ ↦ h₁.elim)).choose⟩

/-- A sheaf of sets has at most one section over an object covered by the empty sieve. -/
lemma Presieve.IsSheaf.subsingleton_obj_of_bot_mem (J : GrothendieckTopology C)
    {P : Cᵒᵖ ⥤ Type w} (hP : Presieve.IsSheaf J P) {Z : C} (hZ : (⊥ : Sieve Z) ∈ J Z) :
    Subsingleton (P.obj (op Z)) := by
  obtain ⟨_t, -, hu⟩ := hP ⊥ hZ (fun _ _ hf ↦ hf.elim) (fun _ _ _ _ _ _ _ h₁ ↦ h₁.elim)
  exact ⟨fun p q ↦ (hu p fun _ _ hf ↦ hf.elim).trans (hu q fun _ _ hf ↦ hf.elim).symm⟩

/-- Let `π i : V i ⟶ B` be a covering family of monomorphisms such that every object with morphisms
to two distinct members over `B` is covered by the empty sieve. Then every family of sections of a
sheaf of sets over the `V i` is the restriction of a unique section over `B`. -/
@[sga "4 II 4.6.2" "more general"]
theorem Presieve.IsSheaf.existsUnique_section_of_disjoint_arrows
    {P : Cᵒᵖ ⥤ Type w} (hP : Presieve.IsSheaf J P) (π : ∀ i, V i ⟶ B)
    (hcov : Sieve.ofArrows V π ∈ J B) (hmono : ∀ i, Mono (π i))
    (hdisj : ∀ i j, i ≠ j → ∀ {Z : C} (gi : Z ⟶ V i) (gj : Z ⟶ V j),
      gi ≫ π i = gj ≫ π j → (⊥ : Sieve Z) ∈ J Z)
    (x : ∀ i, P.obj (op (V i))) :
    ∃! t : P.obj (op B), ∀ i, P.map (π i).op t = x i := by
  refine (Presieve.isSheafFor_arrows_iff _ _).1 (hP.isSheafFor _ hcov) x ?_
  intro i j Z gi gj h
  rcases eq_or_ne i j with rfl | hij
  · have := hmono i
    rw [(cancel_mono (π i)).1 h]
  · have := hP.subsingleton_obj_of_bot_mem J (hdisj i j hij gi gj h)
    exact Subsingleton.elim _ _

end CategoryTheory
