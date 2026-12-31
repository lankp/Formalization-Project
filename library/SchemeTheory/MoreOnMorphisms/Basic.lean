/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Reduced closed subschemes and fibres

## Main results

* `AlgebraicGeometry.isReduced_nilradical_subscheme`: the reduction of a scheme is reduced.
* `AlgebraicGeometry.ker_eq_nilradical_of_support_eq_top`: a surjective closed immersion of a
  reduced scheme is the inclusion of the reduction.
* `AlgebraicGeometry.isReduced_fiber_comp`: the fibres of the restriction to an open subscheme of a
  morphism with reduced fibres are reduced.
* `AlgebraicGeometry.Scheme.Hom.apply_fiberι`: a morphism maps its fibre over `y` to `y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The closed subscheme defined by the nilradical is reduced. -/
theorem isReduced_nilradical_subscheme (X : Scheme.{u}) : IsReduced X.nilradical.subscheme := by
  rw [Scheme.nilradical]
  infer_instance

/-- The ideal sheaf of a surjective closed immersion of a reduced scheme is the nilradical. -/
theorem ker_eq_nilradical_of_support_eq_top {Z W : Scheme.{u}} (i : Z ⟶ W)
    [IsClosedImmersion i] [IsReduced Z] (h : i.ker.support = ⊤) : i.ker = W.nilradical := by
  have hrad : i.ker.radical = i.ker := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    exact (Ideal.radical_eq_iff).2 <| (RingHom.ker_isRadical_iff_reduced_of_surjective
      (i.app_surjective U.1 U.2)).2 inferInstance
  calc
    i.ker = i.ker.radical := hrad.symm
    _ = Scheme.IdealSheafData.vanishingIdeal i.ker.support :=
      (Scheme.IdealSheafData.vanishingIdeal_support).symm
    _ = W.nilradical := by simp [h]

/-- Let `i` be an open immersion.  If the fibre of `f` over `y` is reduced, then so is that of `i ≫
f`. -/
theorem isReduced_fiber_comp {U X Y : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion i] (y : Y) [IsReduced (f.fiber y)] :
    IsReduced ((i ≫ f).fiber y) := by
  have hred : IsReduced (pullback i (f.fiberι y)) :=
    isReduced_of_isOpenImmersion (pullback.snd i (f.fiberι y))
  exact ObjectProperty.prop_of_iso IsReduced
    (pullbackRightPullbackFstIso f (Y.fromSpecResidueField y) i) hred

namespace Scheme.Hom

/-- A morphism `f` maps the points of its fibre over `y` to `y`. -/
theorem apply_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (x : f.fiber y) :
    f (f.fiberι y x) = y := by
  have h : f.fiberι y x ∈ f ⁻¹' {y} := f.range_fiberι y ▸ Set.mem_range_self x
  simpa using h

end Scheme.Hom

end AlgebraicGeometry
