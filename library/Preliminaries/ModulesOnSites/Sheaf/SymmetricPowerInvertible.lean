/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# The symmetric powers of an invertible sheaf of modules are its tensor powers

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open scoped TensorProduct

universe t a v u w

namespace SheafOfModules

/-- An isomorphism of sheaves of modules is injective on sections. -/
theorem injective_iso_hom_val_app {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{t}} {M N : SheafOfModules.{a} R} (e : M ≅ N) (U : Cᵒᵖ) :
    Function.Injective (ConcreteCategory.hom (e.hom.val.app U)) := by
  have h : ∀ z : M.val.obj U, ConcreteCategory.hom (e.inv.val.app U)
      (ConcreteCategory.hom (e.hom.val.app U) z) = z := fun z ↦
    congrArg (fun f : M ⟶ M ↦ ConcreteCategory.hom (f.val.app U) z) e.hom_inv_id
  exact fun x y hxy ↦ (h x).symm.trans ((congrArg _ hxy).trans (h y))

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M : SheafOfModules.{a} R} {A : GradedAlgebra.{t, a} R}

/-- A tensor algebra whose generators commute is a symmetric algebra. -/
theorem IsTensorAlgebra.isSymmetricAlgebra {ι : M ⟶ A.piece 1} (hA : IsTensorAlgebra A ι)
    (hc : PairwiseCommutes ι) : IsSymmetricAlgebra A ι :=
  ⟨hc, fun B κ _ ↦ hA.2 B κ trivial⟩

end GradedAlgebra

namespace TensorExteriorSymmetricAlgebras

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)} (A : TensorExteriorSymmetricAlgebras J F)

/-- If `s ⊗ u = u ⊗ s` for sections of `F`, then the generators of its tensor algebra commute. -/
theorem pairwiseCommutes_tensorGenerator
    (hbr : ∀ (U : Cᵒᵖ) (s u : F.val.obj U),
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj F.val F.val)).app U (s ⊗ₜ[Osharp.obj.obj U] u) =
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj F.val F.val)).app U (u ⊗ₜ[Osharp.obj.obj U] s)) :
    GradedAlgebra.PairwiseCommutes A.tensorGenerator := by
  intro U s u
  have key : ∀ x y : F.val.obj U,
      (A.tensorPieceIso 2).hom.val.app U
          ((A.tensor.mul 1 1).app U (A.tensorGenerator.val.app U x)
            ((A.tensorPieceIso 1).inv.val.app U y)) =
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj F.val F.val)).app U
          (x ⊗ₜ[Osharp.obj.obj U] y) :=
    fun x y ↦ A.tensorPieceIso_mul_left 0 U x y
  rw [← A.tensorGenerator_eq] at key
  exact injective_iso_hom_val_app (A.tensorPieceIso 2) U
    ((key s u).trans ((hbr U s u).trans (key u s).symm))

variable (hc : GradedAlgebra.PairwiseCommutes A.tensorGenerator)

include hc

/-- If the generators of the tensor algebra commute, then it is the symmetric algebra. -/
theorem isSymmetricAlgebra_tensor :
    GradedAlgebra.IsSymmetricAlgebra A.tensor A.tensorGenerator :=
  A.tensor_isTensorAlgebra.isSymmetricAlgebra hc

/-- If the generators of the tensor algebra commute, then its pieces are those of the symmetric
algebra. -/
noncomputable def tensorSymmetricPieceIso (n : ℤ) : A.tensor.piece n ≅ A.symmetric.piece n :=
  (A.isSymmetricAlgebra_tensor hc).pieceIso A.symmetric_isSymmetricAlgebra n

/-- If the generators of the tensor algebra of `F` commute, then `Sym^n F ≅ F^{⊗ n}`. -/
noncomputable def symmetricPowerIsoTensorPower (n : ℕ) :
    A.symmetricPower n ≅ tensorPower J F n :=
  (A.tensorSymmetricPieceIso hc (n : ℤ)).symm ≪≫ A.tensorPieceIso n

end TensorExteriorSymmetricAlgebras

end SheafOfModules

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Osharp : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : _root_.SheafOfModules.{w} (toRingCat J Osharp))
  [IsInvertible Osharp.obj (toRingCat J Osharp).property L]

/-- `s ⊗ u = u ⊗ s` for sections of an invertible sheaf of modules. -/
theorem tensorSheafificationUnit_comm_of_isInvertible (U : Cᵒᵖ) (s u : L.val.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj L.val L.val)).app U
        (s ⊗ₜ[Osharp.obj.obj U] u) =
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj L.val L.val)).app U
        (u ⊗ₜ[Osharp.obj.obj U] s) := by
  have h := tensorSections_braidingAt Osharp.obj (toRingCat J Osharp).property U L L s u
  rw [tensorProductBraiding_self Osharp.obj (toRingCat J Osharp).property L] at h
  exact (Tensor.sheafificationForgetAdjunction_unit_app_app_apply (R := Osharp) _ U _).symm.trans
    (h.trans (Tensor.sheafificationForgetAdjunction_unit_app_app_apply (R := Osharp) _ U _))

/-- The generators of the tensor algebra of an invertible sheaf of modules commute. -/
theorem pairwiseCommutes_tensorGenerator_of_isInvertible
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J L) :
    _root_.SheafOfModules.GradedAlgebra.PairwiseCommutes A.tensorGenerator :=
  A.pairwiseCommutes_tensorGenerator (tensorSheafificationUnit_comm_of_isInvertible Osharp L)

/-- `Sym^n L ≅ L^{⊗ n}` for an invertible sheaf of modules `L`. -/
noncomputable def symmetricPowerIsoTensorPowerOfIsInvertible
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J L) (n : ℕ) :
    A.symmetricPower n ≅ _root_.SheafOfModules.tensorPower J L n :=
  A.symmetricPowerIsoTensorPower (pairwiseCommutes_tensorGenerator_of_isInvertible Osharp L A) n

end DCAG.SheafOfModules
