/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple

/-!
# The inverse system of the quotients `F / I ^ n F`

## Main definitions

* `DCAG.Algebraization.adicQuotientSystem`: the inverse system.

## References

* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- If `n ≤ m`, then `I ^ m F ⊆ I ^ n F`. -/
theorem idealPowerMultiple_antitone {X : Scheme.{u}} (I : X.IdealSheafData)
    (F : X.Modules) {n m : ℕ} (h : n ≤ m) :
    idealPowerMultiple I m F ≤ idealPowerMultiple I n F :=
  (idealPowerMultiple_le_iff I m F _).2 fun U ↦
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right h)).trans
      ((idealPowerMultiple_le_iff I n F _).1 le_rfl U)

/-- The inclusion of submodules `N ⊆ M` of a sheaf of modules, as a morphism. -/
def submoduleInclusion {X : Scheme.{u}} {F : X.Modules} {N M : F.Submodule} (h : N ≤ M) :
    (N.toSheafOfModules : X.Modules) ⟶ (M.toSheafOfModules : X.Modules) :=
  SheafOfModules.Submodule.homOfLE h

/-- `submoduleInclusion` respects the inclusions into the sheaf of modules. -/
lemma submoduleInclusion_comp_ι {X : Scheme.{u}} {F : X.Modules} {N M : F.Submodule}
    (h : N ≤ M) :
    submoduleInclusion h ≫ (M.ι : (M.toSheafOfModules : X.Modules) ⟶ F) = N.ι :=
  SheafOfModules.Submodule.homOfLE_ι h

/-- The projection `F / N ⟶ F / M`, for submodules `N ⊆ M`. -/
def quotientMapOfLE {X : Scheme.{u}} {F : X.Modules}
    {N M : F.Submodule} (h : N ≤ M) :
    cokernel (C := X.Modules) N.ι ⟶ cokernel (C := X.Modules) M.ι :=
  cokernel.desc (C := X.Modules) N.ι (cokernel.π (C := X.Modules) M.ι)
    (((congrArg (fun g ↦ g ≫ cokernel.π (C := X.Modules) M.ι)
          (submoduleInclusion_comp_ι h).symm).trans
        (Category.assoc _ _ _)).trans
      ((congrArg (fun g ↦ submoduleInclusion h ≫ g)
          (cokernel.condition (C := X.Modules) M.ι)).trans comp_zero))

/-- `quotientMapOfLE` respects the projections from `F`. -/
theorem quotientMapOfLE_π {X : Scheme.{u}} {F : X.Modules}
    {N M : F.Submodule} (h : N ≤ M) :
    cokernel.π (C := X.Modules) N.ι ≫ quotientMapOfLE h =
      cokernel.π (C := X.Modules) M.ι :=
  cokernel.π_desc _ _ _

/-- The inverse system of the quotients `F / I ^ n F`. -/
def adicQuotientSystem {X : Scheme.{u}} (I : X.IdealSheafData) (F : X.Modules) :
    ℕᵒᵖ ⥤ X.Modules where
  obj n := cokernel (C := X.Modules) (idealPowerMultiple I n.unop F).ι
  map h := quotientMapOfLE (idealPowerMultiple_antitone I F (leOfHom h.unop))
  map_id n := by
    refine coequalizer.hom_ext ?_
    simp only [quotientMapOfLE_π, Category.comp_id]
  map_comp {i j k} f g := by
    refine coequalizer.hom_ext ?_
    rw [quotientMapOfLE_π, ← Category.assoc, quotientMapOfLE_π,
      quotientMapOfLE_π]

end DCAG.Algebraization
