/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LaurentAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerIntegerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# The Laurent algebra of an invertible sheaf of modules

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
  [IsInvertible O hO L]

/-- The isomorphisms of equal degrees are the identity on sections. -/
theorem heq_reindex (U : Cᵒᵖ) {a b : ℤ} (h : a = b)
    (x : (tensorPower O hO L a).val.obj U) :
    HEq (((tensorPowerReindex O hO L h).hom.val.app U) x) x := by
  cases h
  exact HEq.refl _

/-- The multiplication `L^{⊗ n} × L^{⊗ m} ⟶ L^{⊗ (n + m)}`. -/
def mulBilinear (n m : ℤ) :
    SheafOfModules.BilinearMap (tensorPower O hO L n) (tensorPower O hO L m)
      (tensorPower O hO L (n + m)) :=
  PresheafOfModules.toBilinear
    ((Invertible.structureSheafificationAdjunction O hO).unit.app
        ((tensorPower O hO L n).val ⊗ (tensorPower O hO L m).val :
          PresheafOfModules (ringPresheaf O)) ≫
      (coherentMulIso O hO L n m).hom.val)

/-- `mulBilinear` on sections is `coherentMulIso`. -/
theorem mulBilinear_app (n m : ℤ) (U : Cᵒᵖ) (s : (tensorPower O hO L n).val.obj U)
    (t : (tensorPower O hO L m).val.obj U) :
    (mulBilinear O hO L n m).app U s t =
      ((coherentMulIso O hO L n m).hom.val.app U)
        (tensorSectionsAt O hO U (tensorPower O hO L n) (tensorPower O hO L m) s t) :=
  rfl

/-- The section `1` of `L^{⊗ 0} = O`. -/
def oneSection : (tensorPower O hO L 0).sections :=
  (tensorPower O hO L 0).unitHomEquiv (𝟙 _)

/-- The value of `oneSection` is `1`. -/
@[simp]
theorem oneSection_eval (U : Cᵒᵖ) : (oneSection O hO L).eval U = (1 : O.obj U) := rfl

/-- Sections that correspond under an equality of degrees are equal. -/
private theorem heq_of_eq_reindex {U : Cᵒᵖ} {a b : ℤ} {h : a = b}
    {x : (tensorPower O hO L b).val.obj U} {y : (tensorPower O hO L a).val.obj U}
    (e : x = ((tensorPowerReindex O hO L h).hom.val.app U) y) : HEq x y :=
  (heq_of_eq e).trans (heq_reindex O hO L U h y)

/-- `mulBilinear` is associative. -/
theorem mulBilinear_assoc (n m k : ℤ) (U : Cᵒᵖ)
    (x : (tensorPower O hO L n).val.obj U) (y : (tensorPower O hO L m).val.obj U)
    (z : (tensorPower O hO L k).val.obj U) :
    HEq ((mulBilinear O hO L (n + m) k).app U ((mulBilinear O hO L n m).app U x y) z)
      ((mulBilinear O hO L n (m + k)).app U x ((mulBilinear O hO L m k).app U y z)) := by
  let α := Invertible.tensorProductAssociator O hO
    (tensorPower O hO L n) (tensorPower O hO L m) (tensorPower O hO L k)
  let μ₁ := coherentMulIso O hO L n m
  let μ₂ := coherentMulIso O hO L (n + m) k
  let μ₃ := coherentMulIso O hO L m k
  let μ₄ := coherentMulIso O hO L n (m + k)
  let ρ := tensorPowerReindex O hO L (Int.add_assoc n m k).symm
  let S := tensorSectionsAt O hO U
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          ((tensorPower O hO L n))).obj ((tensorPower O hO L m))))
    (tensorPower O hO L k)
    (tensorSectionsAt O hO U (tensorPower O hO L n) (tensorPower O hO L m) x y) z
  have happ := congrArg (fun f ↦ (f.val.app U) S)
    (congrArg Iso.hom (coherentMulIso_assoc O hO L n m k))
  change (μ₂.hom.val.app U)
      ((Invertible.tensorProductIso O hO μ₁ (Iso.refl _)).hom.val.app U S) =
    (ρ.hom.val.app U)
      ((μ₄.hom.val.app U)
        ((Invertible.tensorProductIso O hO (Iso.refl _) μ₃).hom.val.app U
          (α.hom.val.app U S))) at happ
  have leftProduct := tensorSections_tensorProductIsoAt O hO U _ _ _ _ μ₁
    (Iso.refl (tensorPower O hO L k))
    (tensorSectionsAt O hO U (tensorPower O hO L n) (tensorPower O hO L m) x y) z
  have associatorSections := tensorSections_associatorAt O hO U
    (tensorPower O hO L n) (tensorPower O hO L m) (tensorPower O hO L k) x y z
  have rightProduct := (congrArg
    ((Invertible.tensorProductIso O hO (Iso.refl (tensorPower O hO L n)) μ₃).hom.val.app U)
    associatorSections).trans
      (tensorSections_tensorProductIsoAt O hO U _ _ _ _
        (Iso.refl (tensorPower O hO L n)) μ₃ x
        (tensorSectionsAt O hO U (tensorPower O hO L m) (tensorPower O hO L k) y z))
  have multiplicationEquality :=
    (congrArg (μ₂.hom.val.app U) leftProduct).symm.trans
      (happ.trans (congrArg (fun value ↦ (ρ.hom.val.app U) ((μ₄.hom.val.app U) value))
        rightProduct))
  exact heq_of_eq_reindex O hO L multiplicationEquality

/-- `oneSection` is a left unit. -/
theorem mulBilinear_one_mul (n : ℤ) (U : Cᵒᵖ) (x : (tensorPower O hO L n).val.obj U) :
    HEq ((mulBilinear O hO L 0 n).app U ((oneSection O hO L).eval U) x) x := by
  have happ := congrArg (fun f ↦ (f.val.app U)
      (tensorSectionsAt O hO U (SheafOfModules.unit (TensorSheafification.structureSheaf O hO))
        (tensorPower O hO L n) (1 : O.obj U) x))
    (congrArg Iso.hom (coherentMulIso_zero_left O hO L n))
  change ((tensorPowerReindex O hO L (Int.zero_add n)).hom.val.app U)
      ((mulBilinear O hO L 0 n).app U ((oneSection O hO L).eval U) x) =
    ((Invertible.tensorProductLeftUnitor O hO (tensorPower O hO L n)).hom.val.app U)
      (tensorSectionsAt O hO U (SheafOfModules.unit (TensorSheafification.structureSheaf O hO))
        (tensorPower O hO L n) (1 : O.obj U) x) at happ
  rw [tensorSections_leftUnitorAt] at happ
  exact (heq_of_eq_reindex O hO L happ.symm).symm

/-- `oneSection` is a right unit. -/
theorem mulBilinear_mul_one (n : ℤ) (U : Cᵒᵖ) (x : (tensorPower O hO L n).val.obj U) :
    HEq ((mulBilinear O hO L n 0).app U x ((oneSection O hO L).eval U)) x := by
  have happ := congrArg (fun f ↦ (f.val.app U)
      (tensorSectionsAt O hO U (tensorPower O hO L n)
        (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)) x (1 : O.obj U)))
    (congrArg Iso.hom (coherentMulIso_zero_right O hO L n))
  change ((tensorPowerReindex O hO L (Int.add_zero n)).hom.val.app U)
      ((mulBilinear O hO L n 0).app U x ((oneSection O hO L).eval U)) =
    ((Invertible.tensorProductRightUnitor O hO (tensorPower O hO L n)).hom.val.app U)
      (tensorSectionsAt O hO U (tensorPower O hO L n)
        (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)) x (1 : O.obj U)) at happ
  rw [tensorSections_rightUnitorAt] at happ
  exact (heq_of_eq_reindex O hO L happ.symm).symm

/-- `mulBilinear` is commutative. -/
theorem mulBilinear_comm (n m : ℤ) (U : Cᵒᵖ)
    (x : (tensorPower O hO L n).val.obj U) (y : (tensorPower O hO L m).val.obj U) :
    HEq ((mulBilinear O hO L n m).app U x y) ((mulBilinear O hO L m n).app U y x) := by
  have happ := congrArg (fun f ↦ (f.val.app U)
      (tensorSectionsAt O hO U (tensorPower O hO L n) (tensorPower O hO L m) x y))
    (congrArg Iso.hom (coherentMulIso_comm O hO L n m))
  change (mulBilinear O hO L n m).app U x y =
    ((tensorPowerReindex O hO L (Int.add_comm m n)).hom.val.app U)
      ((coherentMulIso O hO L m n).hom.val.app U
        ((Invertible.tensorProductBraiding O hO (tensorPower O hO L n)
            (tensorPower O hO L m)).hom.val.app U
          (tensorSectionsAt O hO U (tensorPower O hO L n)
            (tensorPower O hO L m) x y))) at happ
  rw [tensorSections_braidingAt] at happ
  exact heq_of_eq_reindex O hO L happ

/-- The sheaf of graded algebras `⨁ n, L^{⊗ n}` over all integers `n`. -/
def laurentAlgebra :
    SheafOfModules.GradedAlgebra.{w, w} (TensorSheafification.structureSheaf O hO) where
  piece n := tensorPower O hO L n
  mul := mulBilinear O hO L
  one := oneSection O hO L
  mul_assoc := mulBilinear_assoc O hO L
  one_mul := mulBilinear_one_mul O hO L
  mul_one := mulBilinear_mul_one O hO L

/-- The degree-`n` piece of the Laurent algebra is `L^{⊗ n}`. -/
@[simp]
theorem laurentAlgebra_piece (n : ℤ) :
    (laurentAlgebra O hO L).piece n = tensorPower O hO L n :=
  rfl

/-- The multiplication of the Laurent algebra is `mulBilinear`. -/
@[simp]
theorem laurentAlgebra_mul (n m : ℤ) :
    (laurentAlgebra O hO L).mul n m = mulBilinear O hO L n m :=
  rfl

/-- The unit of the Laurent algebra is `oneSection`. -/
@[simp]
theorem laurentAlgebra_one : (laurentAlgebra O hO L).one = oneSection O hO L := rfl

/-- The Laurent algebra is commutative. -/
theorem laurentAlgebra_mul_comm (n m : ℤ) (U : Cᵒᵖ)
    (x : ((laurentAlgebra O hO L).piece n).val.obj U)
    (y : ((laurentAlgebra O hO L).piece m).val.obj U) :
    HEq (((laurentAlgebra O hO L).mul n m).app U x y)
      (((laurentAlgebra O hO L).mul m n).app U y x) :=
  mulBilinear_comm O hO L n m U x y

end DCAG.SheafOfModules.TensorPower
