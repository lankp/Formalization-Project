/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/GradedAlgebraPullbackComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistAlgebra

/-!
# Inverse images of a graded algebra along a composite

Let `k : X ⟶ Y` and `h : Y ⟶ Z` be morphisms of schemes and `𝒜` a graded algebra on `Z`. The
isomorphism `k^*h^* ≅ (k ≫ h)^*` of functors gives an isomorphism of graded algebras
`k^*h^*𝒜 ≅ (k ≫ h)^*𝒜`.

## Main definitions

* `DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp.pullbackGradedAlgebraCompIso`: this isomorphism.
* `DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp.pullbackGradedAlgebraCongrIso`: the isomorphism
  `f^*𝒜 ≅ f'^*𝒜` for `f = f'`.

## Main results

* `SheafOfModules.GradedAlgebra.iso_hom_app_one_eval`: an isomorphism of graded algebras respects
  the unit.
* `DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp.mulSheaf_comp_pullbackComp`: the isomorphism
  `k^*h^* ≅ (k ≫ h)^*` respects the multiplication.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open scoped TensorProduct

universe u

namespace SheafOfModules.GradedAlgebra

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {A B : GradedAlgebra.{u, u} R}

/-- Let `f` be a homomorphism of graded algebras and `n = m`. Sections of degree `n` and `m` that
are equal along `n = m` have images that are equal along `n = m`. -/
theorem heq_hom_app (f : A ⟶ B) {n m : ℤ} (h : n = m) (U : Cᵒᵖ) {a : (A.piece n).val.obj U}
    {b : (A.piece m).val.obj U} (hab : HEq a b) :
    HEq ((f.app n).val.app U a) ((f.app m).val.app U b) := by
  subst h
  rw [eq_of_heq hab]

/-- An isomorphism of graded algebras sends the unit to the unit. -/
theorem iso_hom_app_one_eval (e : A ≅ B) (U : Cᵒᵖ) :
    (e.hom.app 0).val.app U (A.one.eval U) = B.one.eval U := by
  set u := (e.hom.app 0).val.app U (A.one.eval U)
  set x := (e.inv.app 0).val.app U (B.one.eval U)
  have hx : (e.hom.app 0).val.app U x = B.one.eval U :=
    congrArg (fun f : B ⟶ B ↦ (f.app 0).val.app U (B.one.eval U)) e.inv_hom_id
  have h2 : HEq ((e.hom.app (0 + 0)).val.app U ((A.mul 0 0).app U (A.one.eval U) x))
      ((e.hom.app 0).val.app U x) := heq_hom_app e.hom (zero_add 0) U (A.one_mul 0 U x)
  rw [e.hom.map_mul 0 0 U, hx] at h2
  exact eq_of_heq ((B.mul_one 0 U u).symm.trans h2)

end SheafOfModules.GradedAlgebra

namespace DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp

open DCAG.AlgebraicGeometry.RelativeProjMapTwist DCAG.AlgebraicGeometry.TwistMulLeg

variable {X Y Z : Scheme.{u}}
  (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z.toRingedSpace))

/-- The isomorphism `k^*h^* ≅ (k ≫ h)^*` commutes with the multiplications of `k^*h^*𝒜` and
`(k ≫ h)^*𝒜`, as morphisms from the tensor product. -/
theorem mulSheaf_comp_pullbackComp (k : X ⟶ Y) (h : Y ⟶ Z) (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (pullbackGradedAlgebra k.toLRSHom.toShHom
        (pullbackGradedAlgebra h.toLRSHom.toShHom G)) i j ≫
        (Scheme.Modules.pullbackComp k h).hom.app (G.piece (i + j)) =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
          ((((Scheme.Modules.pullbackComp k h).hom.app (G.piece i)),
            ((Scheme.Modules.pullbackComp k h).hom.app (G.piece j))) : (_, _) ⟶ (_, _)) ≫
        SheafOfModules.GradedAlgebra.mulSheaf
          (pullbackGradedAlgebra (k ≫ h).toLRSHom.toShHom G) i j := by
  rw [mulSheaf_pullbackGradedAlgebra_eq_pbMul k, mulSheaf_pullbackGradedAlgebra_eq_pbMul h,
    mulSheaf_pullbackGradedAlgebra_eq_pbMul (k ≫ h)]
  exact mul_pullbackComp k h _

omit G in
/-- A family of morphisms between the pieces of two graded algebras that commutes with the
multiplications as morphisms from the tensor products respects the products of local sections. -/
theorem map_mul_of_mulSheaf_comp_tensorSheafMap {W : Scheme.{u}}
    {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf W.toRingedSpace)}
    (e : ∀ n : ℤ, A.piece n ⟶ B.piece n) (i j : ℤ)
    (hsq : SheafOfModules.GradedAlgebra.mulSheaf A i j ≫ e (i + j) =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨W.toRingedSpace.presheaf, W.toRingedSpace.IsSheaf⟩)).map
        ((e i, e j) : (_, _) ⟶ (_, _)) ≫
        SheafOfModules.GradedAlgebra.mulSheaf B i j)
    (U : (Opens W.carrier)ᵒᵖ) (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    (e (i + j)).val.app U ((A.mul i j).app U x y) =
      (B.mul i j).app U ((e i).val.app U x) ((e j).val.app U y) := by
  refine Eq.trans (congrArg (Hom.app (e (i + j)).val U)
    (SheafOfModules.GradedAlgebra.mulSheaf_unit A i j U x y).symm) ?_
  refine Eq.trans (congrArg (fun φ ↦ Hom.app (SheafOfModules.Hom.val φ) U
    ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y))) hsq) ?_
  refine Eq.trans (congrArg (Hom.app (SheafOfModules.GradedAlgebra.mulSheaf B i j).val U)
    (DCAG.RingedSpace.tensorSheaf_map_unit_tmul W.toRingedSpace (e i) (e j) U x y)) ?_
  exact SheafOfModules.GradedAlgebra.mulSheaf_unit B i j U _ _

/-- The isomorphism of graded algebras `k^*h^*𝒜 ≅ (k ≫ h)^*𝒜`, given in each degree by
`k^*h^* ≅ (k ≫ h)^*`. -/
def pullbackGradedAlgebraCompIso (k : X ⟶ Y) (h : Y ⟶ Z) :
    pullbackGradedAlgebra k.toLRSHom.toShHom (pullbackGradedAlgebra h.toLRSHom.toShHom G) ≅
      pullbackGradedAlgebra (k ≫ h).toLRSHom.toShHom G :=
  SheafOfModules.GradedAlgebra.isoOfPieceIso
    (fun n ↦ (Scheme.Modules.pullbackComp k h).app (G.piece n))
    (fun i j U x y ↦ map_mul_of_mulSheaf_comp_tensorSheafMap
      (A := pullbackGradedAlgebra k.toLRSHom.toShHom (pullbackGradedAlgebra h.toLRSHom.toShHom G))
      (B := pullbackGradedAlgebra (k ≫ h).toLRSHom.toShHom G)
      (fun n ↦ (Scheme.Modules.pullbackComp k h).hom.app (G.piece n)) i j
      (mulSheaf_comp_pullbackComp G k h i j) U x y)

/-- The isomorphism `k^*h^*𝒜 ≅ (k ≫ h)^*𝒜` sends the unit to the unit. -/
theorem pullbackGradedAlgebraCompIso_one_eval (k : X ⟶ Y) (h : Y ⟶ Z)
    (U : (Opens X.carrier)ᵒᵖ) :
    ((Scheme.Modules.pullbackComp k h).hom.app (G.piece 0)).val.app U
        ((pullbackGradedAlgebra k.toLRSHom.toShHom
          (pullbackGradedAlgebra h.toLRSHom.toShHom G)).one.eval U) =
      (pullbackGradedAlgebra (k ≫ h).toLRSHom.toShHom G).one.eval U :=
  SheafOfModules.GradedAlgebra.iso_hom_app_one_eval (pullbackGradedAlgebraCompIso G k h) U

/-- The isomorphism of graded algebras `f^*𝒜 ≅ f'^*𝒜` for `f = f'`. -/
def pullbackGradedAlgebraCongrIso {f f' : X ⟶ Z} (hff : f = f') :
    pullbackGradedAlgebra f.toLRSHom.toShHom G ≅ pullbackGradedAlgebra f'.toLRSHom.toShHom G :=
  SheafOfModules.GradedAlgebra.isoOfPieceIso
    (fun n ↦ (Scheme.Modules.pullbackCongr hff).app (G.piece n))
    (fun i j U x y ↦ by subst hff; rfl)

/-- The isomorphism `f^*𝒜 ≅ f'^*𝒜` sends the unit to the unit. -/
theorem pullbackGradedAlgebraCongrIso_one_eval {f f' : X ⟶ Z} (hff : f = f')
    (U : (Opens X.carrier)ᵒᵖ) :
    ((Scheme.Modules.pullbackCongr hff).hom.app (G.piece 0)).val.app U
        ((pullbackGradedAlgebra f.toLRSHom.toShHom G).one.eval U) =
      (pullbackGradedAlgebra f'.toLRSHom.toShHom G).one.eval U :=
  SheafOfModules.GradedAlgebra.iso_hom_app_one_eval (pullbackGradedAlgebraCongrIso G hff) U

end DCAG.AlgebraicGeometry.GradedAlgebraPullbackComp

end
