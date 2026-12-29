/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Gluing a submodule of a module on a scheme across a two-element open cover

A submodule of an `𝒪_X`-module `M` in the sense of `SheafOfModules.Submodule` is a family of
submodules of the sections of `M`, stable under restriction, whose membership condition is local.
Such families are closed under sectionwise intersection, which is what makes them a convenient
vehicle for gluing: if `X = W ∪ V` and a submodule is prescribed on `W` and on `V`, the two
prescriptions are combined by an intersection rather than by a construction.

The device is the *`V`-saturation* `DCAG.AlgebraicGeometry.Subsheaf.sat V N`, whose sections over
an open `T` are the sections of `M` whose restriction to `T ⊓ V` is a section of `N`. It agrees
with `N` on opens contained in `V` and imposes no condition away from `V`, so for `C ≤ B` agreeing
with `B` over `W ⊓ V` the submodule `inter B (sat V C)` is `B` on opens contained in `W` and `C` on
opens contained in `V`.

## Main definitions

* `DCAG.AlgebraicGeometry.Subsheaf.res` is restriction of sections of an `𝒪_X`-module along an
  inclusion of opens.
* `DCAG.AlgebraicGeometry.Subsheaf.satObj` and `DCAG.AlgebraicGeometry.Subsheaf.sat` are the
  `V`-saturation of a submodule, sectionwise and as a submodule.
* `DCAG.AlgebraicGeometry.Subsheaf.inter` is the sectionwise intersection of two submodules.

## Main results

* `DCAG.AlgebraicGeometry.Subsheaf.mem_of_local`: membership in a submodule is a local
  condition, in the form of an open cover of the domain of definition of a section.

## Implementation notes

The structure field `SheafOfModules.Submodule.map` is phrased with `PresheafOfModules.restrictₛₗ`
and the sections of `M` over an open `T` are displayed as `M.val.obj (op T)` rather than as
`Γ(M, T)`; the two are definitionally equal but not syntactically so, which defeats `rewrite`
inside the structure fields. Every rewriting step is therefore factored into a standalone lemma
whose binders carry the `Γ(M, T)` form, and the structure fields only apply those lemmas.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Subsheaf

variable {X : Scheme.{u}} {M : X.Modules}

/-- Restriction of a section of an `𝒪_X`-module along an inclusion of opens. -/
noncomputable def res (M : X.Modules) {T T' : X.Opens} (h : T' ≤ T) (s : Γ(M, T)) : Γ(M, T') :=
  M.presheaf.map (homOfLE h).op s

/-- Restriction is transitive. -/
lemma res_res {T T' T'' : X.Opens} (h : T' ≤ T) (h' : T'' ≤ T') (s : Γ(M, T)) :
    res M h' (res M h s) = res M (h'.trans h) s := by
  rw [res, res, res, ← comp_apply, ← Functor.map_comp]; rfl

/-- Restriction along the identity inclusion is the identity. -/
lemma res_self {T : X.Opens} (h : T ≤ T) (s : Γ(M, T)) : res M h s = s := by
  rw [res, show (homOfLE h).op = 𝟙 (op T) from rfl, CategoryTheory.Functor.map_id]; rfl

/-- Membership in a submodule is local: a section all of whose restrictions to the members of an
open cover of its domain of definition lie in the submodule lies in the submodule. -/
lemma mem_of_local (N : SheafOfModules.Submodule M) {T : X.Opens} (s : Γ(M, T))
    (h : ∀ x ∈ T, ∃ (V : X.Opens) (hV : V ≤ T), x ∈ V ∧ res M hV s ∈ N.obj (op V)) :
    s ∈ N.obj (op T) := by
  refine N.isSheaf s ?_
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨V, hV, hxV, hmem⟩ := h x hx
  exact ⟨V, homOfLE hV, hmem, hxV⟩

/-- A submodule is stable under restriction of sections. -/
lemma mem_of_le (N : SheafOfModules.Submodule M) {T T' : X.Opens} (h : T' ≤ T) {s : Γ(M, T)}
    (hs : s ∈ N.obj (op T)) : res M h s ∈ N.obj (op T') :=
  N.map_mem (homOfLE h).op hs

/-- The sectionwise intersection of two submodules of `M`. The infimum of the complete lattice
`SheafOfModules.Submodule M` is computed sectionwise and would do, but its instances are stated
for a sheaf of rings on a site and are not found for the sheaf of rings of a scheme. -/
noncomputable def inter (B C : SheafOfModules.Submodule M) : SheafOfModules.Submodule M where
  obj T := B.obj T ⊓ C.obj T
  map f := le_inf (inf_le_left.trans (B.map f)) (inf_le_right.trans (C.map f))
  isSheaf := by
    intro T s hs
    rw [Opens.mem_grothendieckTopology] at hs
    refine ⟨mem_of_local B s fun x hx => ?_, mem_of_local C s fun x hx => ?_⟩
    · obtain ⟨P, f, hmem, hxP⟩ := hs x hx
      exact ⟨P, leOfHom f, hxP, hmem.1⟩
    · obtain ⟨P, f, hmem, hxP⟩ := hs x hx
      exact ⟨P, leOfHom f, hxP, hmem.2⟩

section Gluing

variable (W V : X.Opens) (B C : SheafOfModules.Submodule M)

/-- A sectionwise intersection agrees with its first factor on any family of opens on which the
first factor is contained in the second. -/
theorem inter_obj_of_le_left (hagree : ∀ P : X.Opens, P ≤ W → B.obj (op P) ≤ C.obj (op P))
    {T : X.Opens} (hT : T ≤ W) : (inter B C).obj (op T) = B.obj (op T) :=
  le_antisymm (fun _ hs => hs.1) (fun _ hs => ⟨hs, hagree T hT hs⟩)

/-- A sectionwise intersection agrees with its second factor on any family of opens on which the
second factor is contained in the first. -/
theorem inter_obj_of_le_right (hagree : ∀ P : X.Opens, P ≤ V → C.obj (op P) ≤ B.obj (op P))
    {T : X.Opens} (hT : T ≤ V) : (inter B C).obj (op T) = C.obj (op T) :=
  le_antisymm (fun _ hs => hs.2) (fun _ hs => ⟨hagree T hT hs, hs⟩)

end Gluing

end DCAG.AlgebraicGeometry.Subsheaf
