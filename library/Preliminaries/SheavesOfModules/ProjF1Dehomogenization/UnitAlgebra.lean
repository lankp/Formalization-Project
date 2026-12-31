/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1Dehomogenization/UnitAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits

/-!
# The graded algebra `𝒪[x, x⁻¹]`

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.IsCommutativeRingSheaf`: a sheaf of rings is
  commutative if any two of its sections over an object commute.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.unitMul`: the product of a commutative sheaf of
  rings as a bilinear map.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.unitGradedAlgebra`: the graded algebra `𝒪[x, x⁻¹]`:
  every homogeneous part is the structure sheaf, and the product is that of the sheaf of rings.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

universe w t v u

section UnitAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{t})

/-- A section of the structure sheaf as a module, seen in the sheaf of rings. -/
def ofUnit {W : Cᵒᵖ} (x : (SheafOfModules.unit R).val.obj W) : R.obj.obj W := x

/-- A section of the sheaf of rings, seen in the structure sheaf as a module. -/
def toUnit {W : Cᵒᵖ} (x : R.obj.obj W) : (SheafOfModules.unit R).val.obj W := x

/-- The maps `ofUnit` and `toUnit` are inverse to each other. -/
@[simp]
theorem ofUnit_toUnit {W : Cᵒᵖ} (x : R.obj.obj W) : ofUnit R (toUnit R x) = x := rfl

/-- The maps `toUnit` and `ofUnit` are inverse to each other. -/
@[simp]
theorem toUnit_ofUnit {W : Cᵒᵖ} (x : (SheafOfModules.unit R).val.obj W) :
    toUnit R (ofUnit R x) = x := rfl

/-- The map `ofUnit` as a homomorphism of groups. -/
def ofUnitHom (W : Cᵒᵖ) : (SheafOfModules.unit R).val.obj W →+ R.obj.obj W where
  toFun := ofUnit R
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The homomorphism `ofUnitHom` is `ofUnit`. -/
@[simp]
theorem ofUnitHom_apply (W : Cᵒᵖ) (x : (SheafOfModules.unit R).val.obj W) :
    ofUnitHom R W x = ofUnit R x :=
  rfl

/-- A sheaf of rings is commutative if any two of its sections over an object commute. -/
@[ega "0 4.1.3"]
def IsCommutativeRingSheaf : Prop :=
  ∀ (W : Cᵒᵖ) (x y : R.obj.obj W), x * y = y * x

variable (hR : IsCommutativeRingSheaf R)

/-- The global section `1` of the structure sheaf as a module. -/
def unitSections : (SheafOfModules.unit R).sections :=
  PresheafOfModules.sectionsMk (M := PresheafOfModules.unit R.obj)
    (fun W ↦ toUnit R 1) (by intro X Y f; exact PresheafOfModules.unit_map_one R.obj f)

/-- The section `unitSections` is `1` over every object. -/
@[simp]
theorem ofUnit_unitSections_eval (W : Cᵒᵖ) :
    ofUnit R ((unitSections R).eval W) = 1 :=
  rfl

/-- The product of a commutative sheaf of rings as a bilinear map. -/
def unitMul :
    SheafOfModules.BilinearMap (SheafOfModules.unit R) (SheafOfModules.unit R)
      (SheafOfModules.unit R) where
  app _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ toUnit R (ofUnit R x * ofUnit R y)
          map_zero' := mul_zero (ofUnit R x)
          map_add' := fun a b ↦ mul_add (ofUnit R x) (ofUnit R a) (ofUnit R b) }
      map_zero' := AddMonoidHom.ext fun y ↦ zero_mul (ofUnit R y)
      map_add' := fun a b ↦
        AddMonoidHom.ext fun y ↦ add_mul (ofUnit R a) (ofUnit R b) (ofUnit R y) }
  map_smul_left _ r x y := _root_.mul_assoc r (ofUnit R x) (ofUnit R y)
  map_smul_right W r x y :=
    Eq.trans (congrArg (fun z : R.obj.obj W ↦ ofUnit R x * z) (hR W r (ofUnit R y)))
      (Eq.trans (_root_.mul_assoc (ofUnit R x) (ofUnit R y) r).symm
        (hR W (ofUnit R x * ofUnit R y) r))
  naturality {_ _} f x y := (R.obj.map f).hom.map_mul (ofUnit R x) (ofUnit R y)

/-- The bilinear map `unitMul` is the product of the sheaf of rings. -/
@[simp]
theorem ofUnit_unitMul_app (W : Cᵒᵖ) (x y : (SheafOfModules.unit R).val.obj W) :
    ofUnit R ((unitMul R hR).app W x y) = ofUnit R x * ofUnit R y :=
  rfl

/-- The graded algebra `𝒪[x, x⁻¹]`: every homogeneous part is the structure sheaf, and the product
is that of the sheaf of rings. -/
def unitGradedAlgebra : SheafOfModules.GradedAlgebra.{t, t} R where
  piece _ := SheafOfModules.unit R
  mul _ _ := unitMul R hR
  one := unitSections R
  mul_assoc _ _ _ _ x y z := heq_of_eq (_root_.mul_assoc (ofUnit R x) (ofUnit R y) (ofUnit R z))
  one_mul _ _ x := heq_of_eq (_root_.one_mul (ofUnit R x))
  mul_one _ _ x := heq_of_eq (_root_.mul_one (ofUnit R x))

/-- The homogeneous parts of `𝒪[x, x⁻¹]` are the structure sheaf. -/
@[simp]
theorem unitGradedAlgebra_piece (n : ℤ) :
    (unitGradedAlgebra R hR).piece n = SheafOfModules.unit R :=
  rfl

end UnitAlgebra

/-! ### The structure sheaf of a scheme -/

section Scheme

universe u'

/-- The structure sheaf of a scheme is commutative. -/
theorem isCommutativeRingSheaf_scheme (X : Scheme.{u'}) :
    IsCommutativeRingSheaf X.ringCatSheaf :=
  fun W x y ↦
    mul_comm (show (X.sheaf.obj.obj W : Type u') from x) (show (X.sheaf.obj.obj W : Type u') from y)

end Scheme

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

end
