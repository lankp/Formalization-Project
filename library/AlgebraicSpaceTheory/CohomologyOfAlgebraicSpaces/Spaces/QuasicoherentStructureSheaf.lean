/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp

/-!
# The structure sheaf as a module

## Main results

* `SheafOfModules.isQuasicoherentOnSite_unit`: the structure sheaf of a ringed site is
  quasi-coherent.
* `PresheafOfModules.isFiniteType_unit`: it is of finite type.
* `one_ne_zero_structureRingSheaf_obj`: on an algebraic space the ring of functions on a nonempty
  étale chart is not zero.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DE, 03DL
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The structure sheaf of a ringed site has a global presentation. -/
theorem hasGlobalPresentation_unit (R : Sheaf J RingCat.{r}) :
    (unit R).HasGlobalPresentation.{u, v, r, r} := by
  refine ⟨PUnit.{max u v r + 1}, PUnit.{max u v r + 1},
    uliftForPresentation.{u, v, r, r, max u v r} (unit R),
    uliftForPresentation.{u, v, r, r, max u v r} (unit R),
    fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, ⟨?_⟩, ⟨?_⟩, 0, 𝟙 _, by rw [zero_comp], ⟨?_⟩⟩
  iterate 2
    exact Cofan.IsColimit.mk _ (fun s ↦ s.inj PUnit.unit)
      (fun _ j ↦ by cases j; exact Category.id_comp _)
      (fun _ _ hk ↦ by simpa using hk PUnit.unit)
  · exact Cofork.IsColimit.mk _ (fun s ↦ s.π) (fun _ ↦ Category.id_comp _)
      (fun _ _ hk ↦ by simpa using hk)

/-- The structure sheaf of a ringed site is quasi-coherent. -/
instance isQuasicoherentOnSite_unit (R : Sheaf J RingCat.{r}) :
    (unit R).IsQuasicoherentOnSite.{u, v, r, r} where
  locally_hasGlobalPresentation U := by
    refine ⟨ULift.{max u v} PUnit, fun _ ↦ U, fun _ ↦ 𝟙 U, ?_,
      fun _ ↦ hasGlobalPresentation_unit (R.over U)⟩
    have htop : Sieve.ofArrows (fun _ : ULift.{max u v} PUnit ↦ U) (fun _ ↦ 𝟙 U) = ⊤ := by
      refine le_antisymm le_top fun Z g _ ↦ ?_
      rw [Sieve.mem_ofArrows_iff]
      exact ⟨ULift.up PUnit.unit, g, by simp⟩
    rw [htop]
    exact J.top_mem U

end SheafOfModules

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Acting by a section of the structure sheaf on the section `1` gives that section back: the
module structure of the structure sheaf on itself is its ring multiplication. -/
private theorem unit_smul_one (R : Sheaf J RingCat.{r}) (X : Cᵒᵖ) (a : R.obj.obj X) :
    a • ((1 : R.obj.obj X) : (SheafOfModules.unit R).val.obj X)
      = (a : (SheafOfModules.unit R).val.obj X) := mul_one a

/-- The structure sheaf of a ringed site is of finite type. -/
theorem isFiniteType_unit (R : Sheaf J RingCat.{r}) :
    IsFiniteType J (SheafOfModules.unit R).val := by
  refine ⟨C, id, J.coversTop_self, fun U ↦ ⟨1, fun _ ↦ (1 : R.obj.obj (op U)), ?_⟩⟩
  intro V f t
  refine ⟨⊤, J.top_mem V, fun W g _ ↦ ⟨fun _ ↦ R.obj.map g.op t, ?_⟩⟩
  rw [Fin.sum_univ_one,
    show ((SheafOfModules.unit R).val.restrictₛₗ (g ≫ f).op) (1 : R.obj.obj (op U))
      = ((1 : R.obj.obj (op W)) : (SheafOfModules.unit R).val.obj (op W)) from
      unit_map_one R.obj (g ≫ f).op]
  exact unit_smul_one R (op W) (R.obj.map g.op t)

end PresheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X : AlgebraicSpaces B S hS}

/-- The ring of functions on an étale chart of an algebraic space that has a point is not zero. -/
theorem one_ne_zero_structureRingSheaf_obj (A : SmallEtale B S hS X.1)
    (w : ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A))) :
    (1 : ToType ((structureRingSheaf B S hS X).obj.obj (op A))) ≠ 0 := by
  intro h
  have h' : (1 : Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj A), ⊤)) = 0 := h
  have h2 := congrArg (((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS X.1).obj A)).presheaf.germ ⊤ w trivial) h'
  simp at h2

end AlgebraicGeometry.Space

end
