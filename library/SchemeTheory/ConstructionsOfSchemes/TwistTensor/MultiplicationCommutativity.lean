/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/MultiplicationCommutativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.MultiplicationAssociativity

/-!
# The unit of the multiplication of the twists on `Proj S`

Let `S` be a graded ring and `X = Proj S`.  The isomorphism `𝒪_X ≅ 𝒪(0)` is a two-sided unit
for the multiplication maps `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.braidedCategoryProj`: the symmetry of the tensor product of
  sheaves of modules on `Proj S`.
* `DCAG.AlgebraicGeometry.TwistTensor.twistUnit`: the unit `𝒪_X ⟶ 𝒪(0)`.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.twistMul_one` and
  `DCAG.AlgebraicGeometry.TwistTensor.one_twistMul`: the two unit laws.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open PresheafOfModules
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

attribute [local instance] monoidalCategoryProj

/-- The symmetry of the tensor product of sheaves of modules on `Proj S` ([Stacks, Tag 01CA]). -/
@[instance_reducible]
def braidedCategoryProj : BraidedCategory (SheafOfModules.{u} (projStructureRing 𝒮)) :=
  DCAG.SheafOfModules.Strict.braidedCategory
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj (isSheaf_structureRingPresheaf 𝒮)

attribute [local instance] braidedCategoryProj

/-- The unit `𝒪_X ⟶ 𝒪(0)` of the multiplication of the twists: the inverse of
`DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit`. -/
def twistUnit : 𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮)) ⟶ twist 𝒮 0 :=
  (ProjEulerSequence.twistingSheafZeroIsoUnit 𝒮).inv

/-- The unit sends a section of `𝒪_X` to the family of its values. -/
theorem twistUnit_val_app_apply (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (r : (𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮))).val.obj U) (x : U.unop) :
    ((twistUnit 𝒮).val.app U r).1 x = HomogeneousLocalization.val (r.1 x) := rfl

/-- A section of `𝒪(c)` with the values of `f w`, for `f : F ⟶ 𝒪(a)` and `a = c`, is the image of
`f w` in `𝒪(c)`. -/
private theorem eq_comp_eqToHom_apply {a c : ℤ} (h : a = c)
    {F : SheafOfModules.{u} (projStructureRing 𝒮)} (f : F ⟶ twist 𝒮 a)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (w : F.val.obj U) (z : (twist 𝒮 c).val.obj U)
    (hz : ∀ x : U.unop, z.1 x = (f.val.app U w).1 x) :
    z = (f ≫ eqToHom (congrArg (twist 𝒮) h)).val.app U w :=
  twist_section_ext 𝒮 U _ _ fun x ↦
    (hz x).trans (eqToHom_twist_val_app_apply 𝒮 h U _ x).symm

/-- The right unit law: on `𝒪(a) ⊗ 𝒪_X`, the unit followed by the multiplication is the right unitor
followed by `𝒪(a) ≅ 𝒪(a + 0)`. -/
theorem twistMul_one (a : ℤ) :
    twist 𝒮 a ◁ twistUnit 𝒮 ≫ twistMul 𝒮 a 0 =
      (ρ_ (twist 𝒮 a)).hom ≫ eqToHom (congrArg (twist 𝒮) (add_zero a).symm) := by
  refine PresheafOfModules.tensorSheaf_hom_ext
    (Osharp := ProjectiveSpectrum.Proj.structureSheaf 𝒮)
    (F := twist 𝒮 a) (G := 𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮)))
    (Q := twist 𝒮 (a + 0)) fun U s r ↦ ?_
  have hL : (twist 𝒮 a ◁ twistUnit 𝒮 ≫ twistMul 𝒮 a 0).val.app U
        ((tensorSheafUnit (twist 𝒮 a) (𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮)))).app U
          (s ⊗ₜ r)) =
      mulSection 𝒮 a 0 U s ((twistUnit 𝒮).val.app U r) :=
    (comp_val_app_apply 𝒮 _ _ U _).trans
      (congrArg ((twistMul 𝒮 a 0).val.app U)
        (DCAG.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit
          (ProjectiveSpectrum.Proj.structureSheaf 𝒮) (isSheaf_structureRingPresheaf 𝒮) U
          (twist 𝒮 a) (twistUnit 𝒮) s r))
  refine hL.trans (eq_comp_eqToHom_apply 𝒮 (add_zero a).symm _ U _ _ fun x ↦ ?_)
  refine Eq.trans ?_ (congrArg (fun y : (twist 𝒮 a).val.obj U ↦ Subtype.val y x)
    (DCAG.TensorSheafWorld.rightUnitor_hom_val_app_tensorSheafUnit
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮) (isSheaf_structureRingPresheaf 𝒮)
      (twist 𝒮 a) U s r)).symm
  rw [mulSection_apply, twistUnit_val_app_apply]
  exact mul_comm _ _

/-- The left unit law: on `𝒪_X ⊗ 𝒪(a)`, the unit followed by the multiplication is the left unitor
followed by `𝒪(a) ≅ 𝒪(0 + a)`. -/
theorem one_twistMul (a : ℤ) :
    twistUnit 𝒮 ▷ twist 𝒮 a ≫ twistMul 𝒮 0 a =
      (λ_ (twist 𝒮 a)).hom ≫ eqToHom (congrArg (twist 𝒮) (zero_add a).symm) := by
  refine PresheafOfModules.tensorSheaf_hom_ext
    (Osharp := ProjectiveSpectrum.Proj.structureSheaf 𝒮)
    (F := 𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮))) (G := twist 𝒮 a)
    (Q := twist 𝒮 (0 + a)) fun U r s ↦ ?_
  have hL : (twistUnit 𝒮 ▷ twist 𝒮 a ≫ twistMul 𝒮 0 a).val.app U
        ((tensorSheafUnit (𝟙_ (SheafOfModules.{u} (projStructureRing 𝒮))) (twist 𝒮 a)).app U
          (r ⊗ₜ s)) =
      mulSection 𝒮 0 a U ((twistUnit 𝒮).val.app U r) s :=
    (comp_val_app_apply 𝒮 _ _ U _).trans
      (congrArg ((twistMul 𝒮 0 a).val.app U)
        (DCAG.TensorSheafWorld.whiskerRight_val_app_tensorSheafUnit
          (ProjectiveSpectrum.Proj.structureSheaf 𝒮) (isSheaf_structureRingPresheaf 𝒮) U
          (twistUnit 𝒮) (twist 𝒮 a) r s))
  refine hL.trans (eq_comp_eqToHom_apply 𝒮 (zero_add a).symm _ U _ _ fun x ↦ ?_)
  refine Eq.trans ?_ (congrArg (fun y : (twist 𝒮 a).val.obj U ↦ Subtype.val y x)
    (DCAG.TensorSheafWorld.leftUnitor_hom_val_app_tensorSheafUnit
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮) (isSheaf_structureRingPresheaf 𝒮)
      (twist 𝒮 a) U r s)).symm
  exact mulSection_apply 𝒮 0 a U ((twistUnit 𝒮).val.app U r) s x

end DCAG.AlgebraicGeometry.TwistTensor
