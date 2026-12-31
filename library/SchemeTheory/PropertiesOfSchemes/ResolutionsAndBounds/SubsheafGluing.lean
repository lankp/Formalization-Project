/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of sections and intersection of submodules

Let `M` be a module on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.Subsheaf.res`: restriction of sections of `M`.
* `DCAG.AlgebraicGeometry.Subsheaf.inter`: the intersection of two submodules of `M`.

## Main results

* `DCAG.AlgebraicGeometry.Subsheaf.mem_of_local`: membership of a section in a submodule is local.
* `DCAG.AlgebraicGeometry.Subsheaf.inter_obj_of_le_left` and
  `DCAG.AlgebraicGeometry.Subsheaf.inter_obj_of_le_right`: the intersection agrees with a factor on
  the opens of `W` if this factor is contained in the other there.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Subsheaf

variable {X : Scheme.{u}} {M : X.Modules}

/-- Restriction of a section of a module along an inclusion of opens. -/
noncomputable def res (M : X.Modules) {T T' : X.Opens} (h : T' ≤ T) (s : Γ(M, T)) : Γ(M, T') :=
  M.presheaf.map (homOfLE h).op s

/-- Restricting a section twice is restricting it once. -/
lemma res_res {T T' T'' : X.Opens} (h : T' ≤ T) (h' : T'' ≤ T') (s : Γ(M, T)) :
    res M h' (res M h s) = res M (h'.trans h) s := by
  exact (M.presheaf.map_comp_apply _ _ s).symm

/-- Restricting a section to its own open does nothing. -/
lemma res_self {T : X.Opens} (h : T ≤ T) (s : Γ(M, T)) : res M h s = s := by
  rw [res, show (homOfLE h).op = 𝟙 (op T) from rfl, CategoryTheory.Functor.map_id]; rfl

/-- A section whose restrictions to the members of an open cover lie in a submodule lies in the
submodule. -/
lemma mem_of_local (N : SheafOfModules.Submodule M) {T : X.Opens} (s : Γ(M, T))
    (h : ∀ x ∈ T, ∃ (V : X.Opens) (hV : V ≤ T), x ∈ V ∧ res M hV s ∈ N.obj (op V)) :
    s ∈ N.obj (op T) := by
  refine N.isSheaf s ?_
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨V, hV, hxV, hmem⟩ := h x hx
  exact ⟨V, homOfLE hV, hmem, hxV⟩

/-- The restrictions of a section of a submodule lie in the submodule. -/
lemma mem_of_le (N : SheafOfModules.Submodule M) {T T' : X.Opens} (h : T' ≤ T) {s : Γ(M, T)}
    (hs : s ∈ N.obj (op T)) : res M h s ∈ N.obj (op T') :=
  N.map_mem (homOfLE h).op hs

/-- The intersection of two submodules of `M`. -/
noncomputable def inter (B C : SheafOfModules.Submodule M) : SheafOfModules.Submodule M where
  obj T := B.obj T ⊓ C.obj T
  map f := le_inf (inf_le_left.trans (B.map f)) (inf_le_right.trans (C.map f))
  isSheaf := by
    intro T s hs
    rw [Opens.mem_grothendieckTopology] at hs
    refine ⟨mem_of_local B s fun x hx ↦ ?_, mem_of_local C s fun x hx ↦ ?_⟩
    · obtain ⟨P, f, hmem, hxP⟩ := hs x hx
      exact ⟨P, leOfHom f, hxP, hmem.1⟩
    · obtain ⟨P, f, hmem, hxP⟩ := hs x hx
      exact ⟨P, leOfHom f, hxP, hmem.2⟩

section Gluing

variable (W V : X.Opens) (B C : SheafOfModules.Submodule M)

/-- If `B` is contained in `C` over the opens of `W`, then their intersection is `B` there. -/
theorem inter_obj_of_le_left (hagree : ∀ P : X.Opens, P ≤ W → B.obj (op P) ≤ C.obj (op P))
    {T : X.Opens} (hT : T ≤ W) : (inter B C).obj (op T) = B.obj (op T) :=
  le_antisymm (fun _ hs ↦ hs.1) (fun _ hs ↦ ⟨hs, hagree T hT hs⟩)

/-- If `C` is contained in `B` over the opens of `V`, then their intersection is `C` there. -/
theorem inter_obj_of_le_right (hagree : ∀ P : X.Opens, P ≤ V → C.obj (op P) ≤ B.obj (op P))
    {T : X.Opens} (hT : T ≤ V) : (inter B C).obj (op T) = C.obj (op T) :=
  le_antisymm (fun _ hs ↦ hs.2) (fun _ hs ↦ ⟨hagree T hT hs, hs⟩)

end Gluing

end DCAG.AlgebraicGeometry.Subsheaf
