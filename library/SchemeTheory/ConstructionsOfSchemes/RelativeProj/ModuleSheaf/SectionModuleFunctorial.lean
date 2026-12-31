/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/SectionModuleFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.SectionModule

/-!
# Functoriality of the graded module of sections

A homomorphism `f : ℳ ⟶ 𝒩` of graded modules over the algebra `𝒜` of a
`DCAG.RelativeProj.Situation` induces `𝒜(U)`-linear maps `ℳ(U) → 𝒩(U)` that preserve degrees and are
compatible with restriction.

## Main definitions

* `DCAG.RelativeProj.Situation.sectionModuleMap`: this map, as an additive map.
* `DCAG.RelativeProj.Situation.sectionModuleMapₗ`: the same, as a linear map.

## Main results

* `DCAG.RelativeProj.Situation.sectionModuleMap_restrict`: it is compatible with restriction.
* `DCAG.RelativeProj.Situation.sectionModuleMap_id` and
  `DCAG.RelativeProj.Situation.sectionModuleMap_comp`: it is functorial in `ℳ`.

## References

* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} {ℳ 𝒩 𝒬 : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra}

section Sections

variable (f : ℳ ⟶ 𝒩) (U : s.base.Opens)

/-- The map induced by `f` on sections of the pieces of degree `n`. -/
noncomputable def sectionModuleMapPiece (n : ℤ) :
    sectionModulePieces ℳ U n →+ sectionModulePieces 𝒩 U n where
  toFun x := (f.app n).val.app (op U) x
  map_zero' := map_zero _
  map_add' := map_add _

/-- The map `ℳ(U) → 𝒩(U)` induced by `f`, as an additive map. -/
noncomputable def sectionModuleMap : sectionModule ℳ U →+ sectionModule 𝒩 U :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (sectionModulePieces 𝒩 U) n).comp (sectionModuleMapPiece f U n)

/-- On sections of degree `n`, the map `ℳ(U) → 𝒩(U)` is that of the pieces of degree `n`. -/
theorem sectionModuleMap_of {n : ℤ} (x : sectionModulePieces ℳ U n) :
    sectionModuleMap f U (DirectSum.of (sectionModulePieces ℳ U) n x) =
      DirectSum.of (sectionModulePieces 𝒩 U) n (sectionModuleMapPiece f U n x) :=
  DirectSum.toAddMonoid_of _ n x

/-- The map `ℳ(U) → 𝒩(U)` preserves degrees. -/
theorem sectionModuleMap_mem_grading {n : ℤ} {z : sectionModule ℳ U}
    (hz : z ∈ sectionModuleGrading ℳ U n) :
    sectionModuleMap f U z ∈ sectionModuleGrading 𝒩 U n := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, (sectionModuleMap_of f U x).symm⟩

/-- On sections of degree `n`, the map `ℳ(U) → 𝒩(U)` is `f.app n`. -/
private theorem sectionModuleMap_of_apply (f : ℳ ⟶ 𝒩) (U : s.base.Opens) {n : ℤ}
    (x : sectionModulePieces ℳ U n) :
    sectionModuleMap f U (DirectSum.of (sectionModulePieces ℳ U) n x) =
      DirectSum.of (sectionModulePieces 𝒩 U) n ((f.app n).val.app (op U) x) :=
  sectionModuleMap_of f U x

/-- The map `ℳ(U) → 𝒩(U)` is linear over `𝒜(U)`. -/
theorem sectionModuleMap_smul (w : s.sectionRing U) (z : sectionModule ℳ U) :
    sectionModuleMap f U (w • z) = w • sectionModuleMap f U z := by
  induction w using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero, zero_smul]
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of j x =>
      refine ((congrArg (sectionModuleMap f U) (sectionModule_of_smul_of ℳ U a x)).trans
        ((sectionModuleMap_of f U (ℳ.smul (i : ℤ) j (op U) a x)).trans
          ((congrArg (DirectSum.of (sectionModulePieces 𝒩 U) ((i : ℤ) + j))
            (f.map_smul (i : ℤ) j (op U) a x)).trans
            (sectionModule_of_smul_of 𝒩 U a ((f.app j).val.app (op U) x)).symm))).trans ?_
      exact congrArg (fun y ↦ DirectSum.of (s.sectionPieces U) i a • y)
        (sectionModuleMap_of f U x).symm
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
  | add w w' hw hw' => rw [add_smul, map_add, hw, hw', add_smul]

/-- The map `ℳ(U) → 𝒩(U)` induced by `f`, as an `𝒜(U)`-linear map. -/
noncomputable def sectionModuleMapₗ :
    sectionModule ℳ U →ₗ[s.sectionRing U] sectionModule 𝒩 U where
  toFun := sectionModuleMap f U
  map_add' := map_add _
  map_smul' := sectionModuleMap_smul f U

/-- The linear map `ℳ(U) → 𝒩(U)` preserves degrees. -/
theorem sectionModuleMapₗ_mem_grading (n : ℤ) (z : sectionModule ℳ U)
    (hz : z ∈ sectionModuleGrading ℳ U n) :
    sectionModuleMapₗ f U z ∈ sectionModuleGrading 𝒩 U n :=
  sectionModuleMap_mem_grading f U hz

end Sections

/-- The maps `ℳ(V) → 𝒩(V)` and `ℳ(U) → 𝒩(U)` are compatible with restriction. -/
theorem sectionModuleMap_restrict (f : ℳ ⟶ 𝒩) {U V : s.base.Opens} (h : U ≤ V)
    (z : sectionModule ℳ V) :
    sectionModuleMap f U (sectionModuleRestrict ℳ h z) =
      sectionModuleRestrict 𝒩 h (sectionModuleMap f V z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of n x =>
    rw [sectionModuleRestrict_of ℳ h x, sectionModuleMap_of_apply, sectionModuleMap_of_apply,
      sectionModuleRestrict_of 𝒩 h]
    refine congrArg (DirectSum.of (sectionModulePieces 𝒩 U) n) ?_
    rw [sectionModuleRestrictPiece_apply, sectionModuleRestrictPiece_apply]
    exact PresheafOfModules.naturality_apply (f.app n).val (homOfLE h).op x
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

/-- The identity of `ℳ` induces the identity of `ℳ(U)`. -/
theorem sectionModuleMap_id (U : s.base.Opens) :
    sectionModuleMap (𝟙 ℳ) U = AddMonoidHom.id (sectionModule ℳ U) := by
  exact DirectSum.addHom_ext fun n x ↦ sectionModuleMap_of_apply ..

/-- The map induced by a composite is the composite of the induced maps. -/
theorem sectionModuleMap_comp (f : ℳ ⟶ 𝒩) (g : 𝒩 ⟶ 𝒬) (U : s.base.Opens) :
    sectionModuleMap (f ≫ g) U =
      (sectionModuleMap g U).comp (sectionModuleMap f U) := by
  refine DirectSum.addHom_ext fun n x ↦ ?_
  rw [sectionModuleMap_of_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    sectionModuleMap_of_apply, sectionModuleMap_of_apply]
  rfl

end DCAG.RelativeProj.Situation
