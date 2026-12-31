/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubalgebraGlueCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# Subalgebras of a sheaf of algebras

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.Subalg`: a family of subrings `obj U` of the sections of a sheaf
  of algebras `A`, which contains the image of the structure sheaf, is stable under restriction and
  is given by a local condition

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.res_res`, `res_self`, `res_app`: restriction of sections of `A`

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}} {A : AlgebraSheaf X}

/-- Restriction from `U` to `V` and then to `W` is restriction from `U` to `W`. -/
theorem res_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : sections A U) :
    (A.right.obj.map (homOfLE h₂).op).hom ((A.right.obj.map (homOfLE h₁).op).hom x) =
      (A.right.obj.map (homOfLE (h₂.trans h₁)).op).hom x :=
  congr(($((A.right.obj.map_comp (homOfLE h₁).op (homOfLE h₂).op).symm)).hom x)

/-- Restriction from `U` to `U` is the identity. -/
theorem res_self {U : X.Opens} (x : sections A U) :
    (A.right.obj.map (homOfLE (le_refl U)).op).hom x = x :=
  congr($(A.right.obj.map_id (op U)).hom x)

/-- The structure map of `A` commutes with restriction. -/
theorem res_app {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    (A.right.obj.map (homOfLE h).op).hom ((A.hom.hom.app (op U)).hom a) =
      (A.hom.hom.app (op V)).hom (X.presheaf.map (homOfLE h).op a) :=
  (congr($(presheaf_map_comp_app A h).hom a)).symm

/-- A subalgebra of a sheaf of algebras `A` on a scheme: a subring of the sections of `A` over each
open that contains the image of the structure sheaf, is stable under restriction, and contains a
section that locally lies in it. -/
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

/-- The sections of the largest subalgebra are all sections of `A`. -/
@[simp] theorem top_obj (U : X.Opens) : (⊤ : Subalg A).obj U = ⊤ := rfl

end Subalg

end DCAG.RelativeSpec.AlgebraSheaf
