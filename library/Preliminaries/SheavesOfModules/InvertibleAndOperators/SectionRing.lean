/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/InvertibleAndOperators/SectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Pullback
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.Algebra.DirectSum.Decomposition
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Graded sections of the twists of an invertible sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.directSumComponentDecomposition`: a direct sum decomposes into the ranges of
  the inclusions of its summands: the component map sends each summand into the corresponding range.
* `DCAG.SheafOfModules.sectionRing`: the section ring of an invertible sheaf `L`: the direct sum of
  the global sections of the nonnegative tensor powers of `L`.
* `DCAG.SheafOfModules.tensorGlobalSection`: the global section of the sheaf tensor product
  determined by a global section of each factor: tensor them as sections of the underlying
  presheaves, then apply the sheafification unit.
* `DCAG.SheafOfModules.sectionRingGrading`: the degree-`n` homogeneous component of the section
  ring: the global sections of the `n`th tensor power, as an additive subgroup of the direct sum.

## Main results

* `DCAG.SheafOfModules.sectionDegreeVAdd`: the degree action of the `ℕ`-graded section ring on the
  `ℤ`-graded section module.
* `DCAG.SheafOfModules.tensorGlobalSection_add_left`: the pairing of global sections is additive in
  its left argument.
* `DCAG.SheafOfModules.tensorGlobalSection_add_right`: the pairing of global sections is additive in
  its right argument.
* `DCAG.SheafOfModules.tensorGlobalSection_zero_left`: Pairing with the zero section on the left
  gives the zero section.
* `DCAG.SheafOfModules.tensorGlobalSection_zero_right`: Pairing with the zero section on the right
  gives the zero section.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped DirectSum TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules

/-- A direct sum decomposes into the ranges of the inclusions of its summands: the component map
sends each summand into the corresponding range. -/
@[instance_reducible]
noncomputable def directSumComponentDecomposition
    {ι : Type*} [DecidableEq ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)] :
    DirectSum.Decomposition (fun i ↦ (DirectSum.of A i).range) := by
  let d : (⨁ i, A i) →+ ⨁ i, (DirectSum.of A i).range :=
    DirectSum.toAddMonoid fun i ↦
      (DirectSum.of (fun i ↦ (DirectSum.of A i).range) i).comp
        (DirectSum.of A i).rangeRestrict
  refine DirectSum.Decomposition.ofAddHom _ d ?_ ?_
  · apply DirectSum.addHom_ext
    intro i x
    simp [d]
  · apply DirectSum.addHom_ext
    intro i ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := hx
    exact (congrArg d (DirectSum.coeAddMonoidHom_of _ i _)).trans (DirectSum.toAddMonoid_of _ i a)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasTerminal C]
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The degree action of the `ℕ`-graded section ring on the `ℤ`-graded section module. -/
scoped instance sectionDegreeVAdd : VAdd ℕ ℤ where
  vadd n j := (n : ℤ) + j

/-- The section ring of an invertible sheaf `L`: the direct sum of the global sections of the
nonnegative tensor powers of `L`. -/
@[stacks 01CV "underlying graded ring", ega "II 4.5.1" "partial"]
abbrev sectionRing (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] : Type _ :=
  (⨁ n : ℕ, (TensorPower.tensorPower O hO L (n : ℤ)).val.obj (op (⊤_ C)))

/-- The global section of the sheaf tensor product determined by a global section of each factor:
tensor them as sections of the underlying presheaves, then apply the sheafification unit. -/
noncomputable def tensorGlobalSection
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj (op (⊤_ C))) (t : G.val.obj (op (⊤_ C))) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F)).obj (G))).val.obj (op (⊤_ C)) :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).unit.app
        (F.val ⊗ G.val)).app (op (⊤_ C)) (s ⊗ₜ[(O.obj (op (⊤_ C)))] t)

/-- The pairing of global sections is additive in its left argument. -/
theorem tensorGlobalSection_add_left
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s₁ s₂ : F.val.obj (op (⊤_ C))) (t : G.val.obj (op (⊤_ C))) :
    tensorGlobalSection O hO F G (s₁ + s₂) t =
      tensorGlobalSection O hO F G s₁ t + tensorGlobalSection O hO F G s₂ t := by
  simp only [tensorGlobalSection, TensorProduct.add_tmul]
  exact map_add _ _ _

/-- The pairing of global sections is additive in its right argument. -/
theorem tensorGlobalSection_add_right
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj (op (⊤_ C))) (t₁ t₂ : G.val.obj (op (⊤_ C))) :
    tensorGlobalSection O hO F G s (t₁ + t₂) =
      tensorGlobalSection O hO F G s t₁ + tensorGlobalSection O hO F G s t₂ := by
  simp only [tensorGlobalSection, TensorProduct.tmul_add]
  exact map_add _ _ _

/-- Pairing with the zero section on the left gives the zero section. -/
theorem tensorGlobalSection_zero_left
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (t : G.val.obj (op (⊤_ C))) :
    tensorGlobalSection O hO F G 0 t = 0 := by
  simp only [tensorGlobalSection, TensorProduct.zero_tmul]
  exact map_zero _

/-- Pairing with the zero section on the right gives the zero section. -/
theorem tensorGlobalSection_zero_right
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj (op (⊤_ C))) :
    tensorGlobalSection O hO F G s 0 = 0 := by
  simp only [tensorGlobalSection, TensorProduct.tmul_zero]
  exact map_zero _

/-- The degree-`n` homogeneous component of the section ring: the global sections of the `n`th
tensor power, as an additive subgroup of the direct sum. -/
noncomputable def sectionRingGrading
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n : ℕ) : AddSubgroup (sectionRing O hO L) :=
  (DirectSum.of _ n).range

end DCAG.SheafOfModules

end
