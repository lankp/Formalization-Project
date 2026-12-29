/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalSheafEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormalSheaf

/-!
# The evaluation formula for the normal sheaf of an effective Cartier divisor

Let `D ⊆ X` be an effective Cartier divisor. The normal sheaf of `D` is identified with the
restriction `𝒪_X(D)|_D` of its associated invertible sheaf, and the identification is
determined by its value on sections: a functional `φ` on the ideal sheaf `ℐ_D`, restricted to
`D` and read on the conormal sheaf through the identification, sends the restriction of a section
`x` of `ℐ_D` to the restriction of `φ(x)`.

## Main results

* `DCAG.SheafOfModules.evaluation_toSheafify`: the evaluation pairing `F^∨ ⊗ F ⟶ 𝒪`, on the
  sheafification-unit image of a pure tensor, is `DCAG.SheafOfModules.evalSection`.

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
  (h𝒪 : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- The evaluation pairing, on the sheafification-unit image of a pure tensor, is
`evalSection`. -/
theorem evaluation_toSheafify
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (U : Cᵒᵖ)
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj U) (x : F.val.obj U) :
    PresheafOfModules.Hom.app (evaluation 𝒪 h𝒪 F).val U
        (PresheafOfModules.Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
          ((dualSheaf 𝒪 h𝒪 F).val ⊗ F.val)) U
          (lam ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪).obj U] x)) =
      evalSection 𝒪 F.val (SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val U lam x :=
  congrArg (fun φ => φ.app U (lam ⊗ₜ x))
    (((Tensor.sheafificationAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).homEquiv
      (PresheafOfModules.tensorObj (O := 𝒪) (dualSheaf 𝒪 h𝒪 F).val F.val)
      (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪))).apply_symm_apply (evaluationPresheaf 𝒪 h𝒪 F))

end Sheafification

end DCAG.SheafOfModules

end
