/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk

/-!
# Sections of a tensor product are locally finite sums

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

noncomputable section

namespace DCAG.SheafOfModules.TensorUnit

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F : SheafOfModules.{u} (structureSheafRing X))

/-- Every section of `F ⊗ G` is locally a finite sum of sections `a ⊗ b`. -/
theorem exists_sieve_sum_toTensorSheafSection
    (G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier)
    (t : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      (F)).obj (G))).val.obj (Opposite.op U)) :
    ∃ S : Sieve U, S ∈ DCAG.SheafOfModules.TensorStalkRingedSpace.JX X U ∧
      ∀ ⦃V : TopologicalSpace.Opens X.carrier⦄ (k : V ⟶ U), S.arrows k →
        ∃ (n : ℕ) (a : Fin n → F.val.obj (Opposite.op V))
          (b : Fin n → G.val.obj (Opposite.op V)),
          ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
            (F)).obj (G))).val.map k.op t =
            ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G
            (Opposite.op V)
              (a j ⊗ₜ[X.presheaf.obj (Opposite.op V)] b j) := by
  refine ⟨_, (DCAG.SheafOfModules.Tensor.isLocallySurjective_sheafificationAdjunction_unit_app
      ⟨X.presheaf, X.IsSheaf⟩
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).imageSieve_mem t,
    fun V k ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨n, a, b, hab⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨n, a, b, hz.symm.trans ?_⟩
  rw [hab]
  exact map_sum (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app (Opposite.op V)).hom _
    Finset.univ

end DCAG.SheafOfModules.TensorUnit
