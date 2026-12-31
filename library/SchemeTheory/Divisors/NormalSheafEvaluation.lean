/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalSheafEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalSheaf

/-!
# The evaluation of the dual of a sheaf of modules

The evaluation `F^∨ ⊗ F ⟶ 𝒪` of a sheaf of modules maps the section given by `λ ⊗ x` to `λ x`.

## Main results

* `DCAG.SheafOfModules.evaluation_toSheafify`

## References

* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite RingedSpaceModuleAdjunction
  TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)
open scoped TensorProduct

universe v u

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- The evaluation `F^∨ ⊗ F ⟶ 𝒪` maps the image of `λ ⊗ x` under sheafification to `λ x`. -/
theorem evaluation_toSheafify
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (U : Cᵒᵖ)
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj U) (x : F.val.obj U) :
    PresheafOfModules.Hom.app (evaluation 𝒪 h𝒪 F).val U
        (PresheafOfModules.Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
          ((dualSheaf 𝒪 h𝒪 F).val ⊗ F.val)) U
          (lam ⊗ₜ[(ringPresheaf 𝒪).obj U] x)) =
      evalSection 𝒪 F.val (SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val U lam x :=
  congrArg (fun φ ↦ φ.app U (lam ⊗ₜ x))
    (((Tensor.sheafificationAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).homEquiv
      (PresheafOfModules.tensorObj (O := 𝒪) (dualSheaf 𝒪 h𝒪 F).val F.val)
      (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪))).apply_symm_apply (evaluationPresheaf 𝒪 h𝒪 F))

end Sheafification

end DCAG.SheafOfModules

end
