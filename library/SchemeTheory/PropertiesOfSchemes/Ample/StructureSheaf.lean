/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Ample/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.Defs

/-!
# The nonvanishing locus of a section of the structure sheaf

The nonvanishing locus of a global section of the structure sheaf is the basic open of that section.
So the structure sheaf of an affine scheme is ample.

## Main definitions

* `DCAG.SheafOfModules.unitSections`: the section `1` of the structure sheaf.

## Main results

* `DCAG.SheafOfModules.nonvanishingLocus_unit_eq_basicOpen`: the first statement above.
* `DCAG.SheafOfModules.nonvanishingLocus_sectionsMap`: nonvanishing loci are invariant under
  isomorphisms of modules.
* `AlgebraicGeometry.Scheme.Modules.isAmple_unit`: the second statement above.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpGerm)

universe u

namespace DCAG.SheafOfModules

section LocalAlgebra

variable {R : Type u} [CommRing R]

/-- A linear map takes `I • ⊤` into `I • ⊤`. -/
theorem map_mem_smul_top {P Q : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (I : Ideal R) (f : P →ₗ[R] Q) {p : P}
    (hp : p ∈ I • (⊤ : Submodule R P)) : f p ∈ I • (⊤ : Submodule R Q) := by
  refine Submodule.smul_induction_on hp ?_ ?_
  · intro a ha y _
    rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- A linear equivalence identifies the submodules `I • ⊤`. -/
theorem mem_smul_top_iff_of_linearEquiv {P Q : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (I : Ideal R) (f : P ≃ₗ[R] Q) (p : P) :
    f p ∈ I • (⊤ : Submodule R Q) ↔ p ∈ I • (⊤ : Submodule R P) := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_mem_smul_top I f.toLinearMap h⟩
  simpa using map_mem_smul_top I f.symm.toLinearMap h

/-- In the module `R`, the submodule `I • ⊤` is contained in `I`. -/
theorem ideal_smul_top_le (I : Ideal R) : I • (⊤ : Submodule R R) ≤ I :=
  Submodule.smul_le.2 fun _ ha r _ ↦ Ideal.mul_mem_right r _ ha

end LocalAlgebra

section Unit

variable (X : RingedSpace.{u, u})

/-- The section `1` of the structure sheaf of a ringed space, as a module over itself. -/
@[ega "0 4.1.1"]
noncomputable def unitSections : (SheafOfModules.unit (structureSheafRing X)).sections :=
  PresheafOfModules.sectionsMk (fun W ↦ unitSection X W.unop)
    (fun {_ _} f ↦ map_one ((structureSheafRing X).obj.map f).hom)

/-- The unit section evaluates on each open `W` to the unit section `1 ∈ Γ(W, O_X)`. -/
@[simp]
theorem unitSections_eval (W : (Opens X.carrier)ᵒᵖ) :
    (unitSections X).eval W = unitSection X W.unop := rfl

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- A point is in the nonvanishing locus of a global section of the structure sheaf if and only if
the germ of the section is a unit. -/
theorem mem_nonvanishingLocus_unit_iff
    (s : (SheafOfModules.unit (structureSheafRing X)).sections) (x : X.carrier) :
    x ∈ nonvanishingLocus (SheafOfModules.unit (structureSheafRing X)) s ↔
      IsUnit (ringGerm X x ⊤ (Opens.mem_top x) (s.eval (op ⊤))) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  change (grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x ⊤ (Opens.mem_top x)
      (s.eval (op ⊤)) ∉ _) ↔ _
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := map_mem_smul_top (IsLocalRing.maximalIdeal (ringStalk X x))
      (unitStalkLinearEquiv X x).symm.toLinearMap h
    simp only [LinearEquiv.coe_coe, unitStalkLinearEquiv_symm_grpGerm] at h2
    exact ideal_smul_top_le _ h2
  · rw [← ringGerm_smul_unitGerm X x ⊤ (Opens.mem_top x)]
    exact Submodule.smul_mem_smul h Submodule.mem_top

/-- The nonvanishing locus of a global section of the structure sheaf is its basic open ([EGA, 0
5.5.2]). -/
theorem nonvanishingLocus_unit_eq_basicOpen
    (s : (SheafOfModules.unit (structureSheafRing X)).sections) :
    nonvanishingLocus (SheafOfModules.unit (structureSheafRing X)) s
      = (X.basicOpen (U := ⊤) (s.eval (op ⊤)) : Set X.carrier) := by
  ext x
  exact Iff.trans (mem_nonvanishingLocus_unit_iff X s x)
    (X.mem_basicOpen (U := ⊤) (s.eval (op ⊤)) x (Opens.mem_top x)).symm

/-- The section `1` of the structure sheaf vanishes nowhere. -/
theorem nonvanishingLocus_unitSections :
    nonvanishingLocus (SheafOfModules.unit (structureSheafRing X)) (unitSections X)
      = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_nonvanishingLocus_unit_iff]
  exact (map_one (ringGerm X x ⊤ (Opens.mem_top x))) ▸ isUnit_one

/-- An isomorphism of modules preserves the nonvanishing locus of a global section. -/
theorem nonvanishingLocus_sectionsMap {L M : SheafOfModules.{u} (structureSheafRing X)}
    (e : L ≅ M) (s : L.sections) :
    nonvanishingLocus M (SheafOfModules.sectionsMap e.hom s) = nonvanishingLocus L s := by
  ext x
  change (grpGerm X M.val x ⊤ (Opens.mem_top x)
      ((SheafOfModules.sectionsMap e.hom s).eval (op ⊤)) ∉ _) ↔ (_ ∉ _)
  refine not_congr ?_
  rw [show (SheafOfModules.sectionsMap e.hom s).eval (op ⊤)
      = (e.hom.val.app (op ⊤)).hom (s.eval (op ⊤)) from rfl,
    ← stalkLinearEquiv_germ X e x ⊤ (Opens.mem_top x) (s.eval (op ⊤))]
  exact mem_smul_top_iff_of_linearEquiv _ (stalkLinearEquiv X e x) _

end Unit

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

variable (Y : Scheme.{u})

/-- The structure sheaf of a scheme is invertible. -/
instance isInvertible_unit :
    DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property
      (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) :=
  DCAG.SheafOfModules.isInvertible_unit _ _

/-- The structure sheaf of an affine scheme is ample. -/
theorem isAmple_unit [IsAffine Y] :
    IsAmple Y (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) := by
  refine ⟨inferInstance, fun x ↦ ⟨1, le_refl 1, ?_⟩⟩
  have e := DCAG.SheafOfModules.TensorPower.tensorPowerOneIso Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property
    (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))
  have h := (nonvanishingLocus_sectionsMap Y.toRingedSpace e.symm
    (unitSections Y.toRingedSpace)).trans (nonvanishingLocus_unitSections Y.toRingedSpace)
  refine ⟨SheafOfModules.sectionsMap e.symm.hom (unitSections Y.toRingedSpace),
    h.ge (Set.mem_univ x), ?_⟩
  convert isAffineOpen_top Y using 1
  exact TopologicalSpace.Opens.ext h

/-- An affine scheme has an ample invertible module. -/
theorem exists_isAmple_of_isAffine [IsAffine Y] :
    ∃ (L : Y.Modules) (hL : DCAG.SheafOfModules.IsInvertible
        Y.toRingedSpace.presheaf (structureSheafRing Y.toRingedSpace).property L),
      @IsAmple Y L hL :=
  ⟨SheafOfModules.unit (structureSheafRing Y.toRingedSpace), inferInstance, isAmple_unit Y⟩

end AlgebraicGeometry.Scheme.Modules
