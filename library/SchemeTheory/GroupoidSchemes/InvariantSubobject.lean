/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/InvariantSubobject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Invariant subobjects of a groupoid scheme

A monomorphism into the object scheme of a groupoid scheme is *invariant* when its
pullbacks along the source and the target of the groupoid define the same subobject of
the arrow scheme.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.subobject_pullback_mk_subschemeι` computes the
  pullback of the subobject presented by an ideal sheaf as the subobject presented by the
  pulled-back ideal sheaf.
* `AlgebraicGeometry.Scheme.IdealSheafData.subobject_mk_subschemeι_inj` says that an ideal
  sheaf is determined by the subobject its closed subscheme presents.

## References

* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The kernel of the arrow of the subobject presented by a monomorphism is the kernel of
that monomorphism. -/
theorem Scheme.Hom.ker_subobject_mk_arrow (f : X ⟶ Y) [Mono f] :
    (Subobject.mk f).arrow.ker = f.ker := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk f, Scheme.Hom.ker_comp_of_isIso]

namespace Scheme.IdealSheafData

/-- Pulling back the subobject presented by a closed subscheme gives the subobject
presented by the pulled-back ideal sheaf. -/
theorem subobject_pullback_mk_subschemeι (I : Y.IdealSheafData) (f : X ⟶ Y) :
    (Subobject.pullback f).obj (Subobject.mk I.subschemeι) =
      Subobject.mk (I.comap f).subschemeι :=
  Subobject.pullback_obj_mk
    (AlgebraicGeometry.isPullback_of_isClosedImmersion (I.comap f).subschemeι I.subschemeι
      (subschemeMap _ _ f (I.le_map_comap f)) f (by simp) (by simp [ker_subschemeι])).flip

/-- An ideal sheaf is determined by the subobject that its closed subscheme presents. -/
theorem subobject_mk_subschemeι_inj {I J : X.IdealSheafData} :
    Subobject.mk I.subschemeι = Subobject.mk J.subschemeι ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [Scheme.Hom.ker_subobject_mk_arrow, ker_subschemeι] using
    congrArg (fun Z : Subobject X ↦ Z.arrow.ker) h

end Scheme.IdealSheafData

end AlgebraicGeometry

end
