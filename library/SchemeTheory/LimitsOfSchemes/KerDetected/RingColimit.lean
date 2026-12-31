/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/KerDetected/RingColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Kernels in a pushout of rings along a surjection
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.GoodDiagramKer

variable {J : Type v} [Category.{w} J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}

/-- In a pushout square of commutative rings whose left-hand edge `f` is surjective, the kernel of
the opposite edge is the image under the top edge of the kernel of `f`. -/
theorem ker_eq_map_of_isPushout_of_surjective {A B C E : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing E] (f : A →+* B) (g : A →+* C) (h : B →+* E) (k : C →+* E)
    (sq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom h) (CommRingCat.ofHom k))
    (hf : Function.Surjective f) :
    RingHom.ker k = Ideal.map g (RingHom.ker f) := by
  let Jd : Ideal C := Ideal.map g (RingHom.ker f)
  have hJ : Jd ≤ RingHom.ker k := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change k (g x) = 0
    have heq : h.comp f = k.comp g := by
      simpa using congrArg CommRingCat.Hom.hom sq.w
    rw [← RingHom.comp_apply, ← heq, RingHom.comp_apply]
    simp [RingHom.mem_ker.mp hx]
  let q : C →+* C ⧸ Jd := Ideal.Quotient.mk Jd
  have hker : RingHom.ker f ≤ RingHom.ker (q.comp g) := fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g hx)
  let l : B →+* C ⧸ Jd := (f.liftOfSurjective hf) ⟨q.comp g, hker⟩
  have hl : l.comp f = q.comp g := f.liftOfSurjective_comp hf ⟨q.comp g, hker⟩
  let t : E →+* C ⧸ Jd :=
    (sq.desc (CommRingCat.ofHom l) (CommRingCat.ofHom q) (CommRingCat.hom_ext hl)).hom
  have ht : t.comp k = q :=
    congrArg CommRingCat.Hom.hom
      (sq.inr_desc (CommRingCat.ofHom l) (CommRingCat.ofHom q) (CommRingCat.hom_ext hl))
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) hJ
  change q x = 0
  rw [← ht]
  simp [RingHom.mem_ker.mp hx]

end AlgebraicGeometry.GoodDiagramKer
