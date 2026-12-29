/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubalgebraGlueCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# Glueing subalgebras of a fixed algebra sheaf along a family of opens

Let `X` be a scheme and `A` a sheaf of commutative `𝒪_X`-algebras, i.e. an object of
`DCAG.RelativeSpec.AlgebraSheaf X = CategoryTheory.Under X.sheaf`. A *concrete subalgebra*
of `A`, `DCAG.RelativeSpec.AlgebraSheaf.Subalg A`, is a subring of `A(U)` for each open `U`
of `X`, containing the image of `Γ(X, U)`, stable under the restriction maps of `A`, and
*local*: a section of `A` lying in the subring locally lies in it. This file glues such
subalgebras along a family of opens of `X`.

Given opens `W i` of `X` and subalgebras `C i` of `A` which agree over every open contained in
two members of the family, `glue W C` is the subalgebra of `A` whose sections over an open `U`
are the sections of `A` over `U` whose restriction to `U ⊓ W i` lies in `C i` for every `i`;
over an open contained in `W j` it is `C j`. The family need not cover `X` or be finite, and `A`
need not be quasi-coherent.

## Main definitions

* `Subalg`: a concrete subalgebra of an algebra sheaf.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}} {A : AlgebraSheaf X}

/-! ### Restriction of sections of an algebra sheaf -/

/-- Restricting twice is restricting once. -/
theorem res_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : sections A U) :
    (A.right.obj.map (homOfLE h₂).op).hom ((A.right.obj.map (homOfLE h₁).op).hom x) =
      (A.right.obj.map (homOfLE (h₂.trans h₁)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← A.right.obj.map_comp]
  rfl

/-- Restricting along the identity does nothing. -/
theorem res_self {U : X.Opens} (x : sections A U) :
    (A.right.obj.map (homOfLE (le_refl U)).op).hom x = x := by
  rw [show (homOfLE (le_refl U)).op = 𝟙 _ from rfl, A.right.obj.map_id]
  rfl

/-- The image in `A` of a section of the structure sheaf restricts to the image of its
restriction. -/
theorem res_app {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    (A.right.obj.map (homOfLE h).op).hom ((A.hom.hom.app (op U)).hom a) =
      (A.hom.hom.app (op V)).hom (X.presheaf.map (homOfLE h).op a) :=
  (congr($(presheaf_map_comp_app A h).hom a)).symm

/-! ### Concrete subalgebras of an algebra sheaf -/

/-- A concrete subalgebra of an algebra sheaf `A`: a subring of the sections of `A` over each open
of `X`, containing the image of the structure sheaf, stable under the restriction maps of `A`, and
local — a section lying in the subring near every point of its open lies in it. -/
structure Subalg (A : AlgebraSheaf X) where
  /-- The subring of sections over each open. -/
  obj : (U : X.Opens) → Subring (sections A U)
  /-- The subring contains the image of the structure sheaf, so it is a subalgebra. -/
  algebraMap_mem (U : X.Opens) (a : Γ(X, U)) : (A.hom.hom.app (op U)).hom a ∈ obj U
  /-- Membership is stable under the restriction maps of `A`. -/
  map_mem {U V : X.Opens} (h : V ≤ U) {x : sections A U} (hx : x ∈ obj U) :
    (A.right.obj.map (homOfLE h).op).hom x ∈ obj V
  /-- Membership is a local condition. -/
  isSheaf {U : X.Opens} (s : sections A U)
    (hs : ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧
      (A.right.obj.map (homOfLE h).op).hom s ∈ obj V) : s ∈ obj U

namespace Subalg

/-- The largest subalgebra of `A` is `A` itself. -/
instance instTop : Top (Subalg A) where
  top :=
    { obj _ := ⊤
      algebraMap_mem _ _ := Subring.mem_top _
      map_mem _ _ _ := Subring.mem_top _
      isSheaf _ _ := Subring.mem_top _ }

/-- The sections of the largest subalgebra over `U` are all of `A(U)`. -/
@[simp] theorem top_obj (U : X.Opens) : (⊤ : Subalg A).obj U = ⊤ := rfl

end Subalg

end DCAG.RelativeSpec.AlgebraSheaf

end
