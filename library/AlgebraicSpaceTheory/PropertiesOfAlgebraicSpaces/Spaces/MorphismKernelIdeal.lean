/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MorphismKernelIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection

/-!
# The kernel of the homomorphism of structure sheaves

## Main definitions

* `AlgebraicGeometry.Space.kernelIdealSheaf`: the ideal sheaf `ker(f♯ : 𝒪_Y ⟶ f_*𝒪_X)` of a morphism
  `f : X ⟶ Y`.

## Main results

* `AlgebraicGeometry.Space.mem_ker_structureSharp_app_map`: the kernel of `f♯` is stable under
  restriction.
* `AlgebraicGeometry.Space.mem_ker_structureSharp_app_of_sieve`: a section lies in the kernel of
  `f♯` if it does so on a covering.
* `AlgebraicGeometry.Space.kernelIdealSheaf_obj`: the sections of `kernelIdealSheaf f` over a chart
  are the kernel of `f♯`.
* `AlgebraicGeometry.Space.kernelIdealSheaf_eq_definingIdealSheaf`: the ideal sheaf of a closed
  subspace is `kernelIdealSheaf` of its inclusion.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- The kernel of `f♯` is stable under restriction. -/
theorem mem_ker_structureSharp_app_map (f : X ⟶ Y) {U V : (SmallEtale B S hS Y.1)ᵒᵖ} (g : U ⟶ V)
    (a : ToType ((structureRingSheaf B S hS Y).obj.obj U))
    (ha : a ∈ RingHom.ker ((structureSharp B S hS f).hom.app U).hom) :
    ((structureRingSheaf B S hS Y).obj.map g).hom a ∈
      RingHom.ker ((structureSharp B S hS f).hom.app V).hom := by
  exact (NatTrans.naturality_apply (structureSharp B S hS f).hom g a).trans
    (by rw [RingHom.mem_ker.1 ha, map_zero])

/-- A section lies in the kernel of `f♯` if it does so on a covering. -/
theorem mem_ker_structureSharp_app_of_sieve (f : X ⟶ Y) (U : (SmallEtale B S hS Y.1)ᵒᵖ)
    (s : ToType ((structureRingSheaf B S hS Y).obj.obj U))
    (T : Sieve U.unop) (hT : T ∈ SmallEtale.topology B S hS Y.1 U.unop)
    (h : ∀ (V : SmallEtale B S hS Y.1) (m : V ⟶ U.unop), T m →
      ((structureRingSheaf B S hS Y).obj.map m.op).hom s ∈
        RingHom.ker ((structureSharp B S hS f).hom.app (op V)).hom) :
    s ∈ RingHom.ker ((structureSharp B S hS f).hom.app U).hom := by
  refine RingHom.mem_ker.2 <| (structureRingSheafDirectImage B S hS f).isSeparated U.unop T hT _ 0
    fun V m hm ↦ ?_
  exact (NatTrans.naturality_apply (structureSharp B S hS f).hom m.op s).symm.trans
    ((RingHom.mem_ker.1 (h V m hm)).trans (map_zero _).symm)

/-- The ideal sheaf `ker(f♯ : 𝒪_Y ⟶ f_*𝒪_X)` of a morphism `f : X ⟶ Y`. -/
noncomputable def kernelIdealSheaf (f : X ⟶ Y) :
    (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule where
  obj U := RingHom.ker ((structureSharp B S hS f).hom.app U).hom
  map g a ha := mem_ker_structureSharp_app_map B S hS f g a ha
  isSheaf {U} s hs :=
    mem_ker_structureSharp_app_of_sieve B S hS f U s _ hs fun _ _ hm ↦ hm

/-- The sections of `kernelIdealSheaf f` over a chart are the kernel of `f♯`. -/
theorem kernelIdealSheaf_obj (f : X ⟶ Y) (U : (SmallEtale B S hS Y.1)ᵒᵖ) :
    (kernelIdealSheaf B S hS f).obj U = RingHom.ker ((structureSharp B S hS f).hom.app U).hom :=
  rfl

/-- The ideal sheaf of a closed subspace is `kernelIdealSheaf` of its inclusion. -/
theorem kernelIdealSheaf_eq_definingIdealSheaf (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    kernelIdealSheaf B S hS (ObjectProperty.homMk Z.1.ι :
        (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) =
      definingIdealSheaf B S hS X Z :=
  rfl

end AlgebraicGeometry.Space

end
