/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/StalkFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.PullbackTensor.Basic

/-!
# The pullback of a tensor product of sheaves of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and `A`, `B` sheaves of `𝒪_Y`-modules.

## Main definitions

* `DCAG.RingedSpace.pullbackTensorIsoApp`: the isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B`.

## Main results

* `DCAG.RingedSpace.pullbackStalkFormula`, `DCAG.RingedSpace.pullbackStalkFormula'`:
  `(f^*G)_x ≅ G_{f(x)} ⊗ 𝒪_{X,x}` over `𝒪_{Y,f(x)}`, for the two module structures on a stalk.
* `DCAG.RingedSpace.isIso_comparison`: the canonical morphism `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` is an
  isomorphism.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u
namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- `(f^*G)_x ≅ G_{f(x)} ⊗ 𝒪_{X,x}` over `𝒪_{Y,f(x)}`, for Mathlib's module structure on the stalk
of a sheaf of modules. -/
@[ega "0 4.3.1", ega "0 6.7.2" "special case"]
theorem pullbackStalkFormula' : PullbackStalkFormula' f :=
  fun G x ↦ exists_modulePullbackStalkLinearEquiv f G x

/-- `(f^*G)_x ≅ G_{f(x)} ⊗ 𝒪_{X,x}` over `𝒪_{Y,f(x)}`, for the module structure
`DCAG.SheafOfModules.stalkModule` on the stalks. -/
theorem pullbackStalkFormula : PullbackStalkFormula f := by
  intro G x
  let _ : Algebra (ringStalk Y (f.hom.base x)) (ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  obtain ⟨e, he⟩ := pullbackStalkFormula' f G x
  refine ⟨transportBaseChangeEquiv
    (DCAG.SheafOfModules.stalkModule_eq X ((pullbackFunctor f).obj G).val x).symm
    (DCAG.SheafOfModules.stalkModule_eq Y G.val (f.hom.base x)).symm e, ?_⟩
  intro V hx s
  exact transportBaseChangeEquiv_eq_one_tmul
    (DCAG.SheafOfModules.stalkModule_eq X ((pullbackFunctor f).obj G).val x).symm
    (DCAG.SheafOfModules.stalkModule_eq Y G.val (f.hom.base x)).symm e _ _ (he V hx s)

/-- The canonical morphism `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` is an isomorphism. -/
instance isIso_comparison (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    IsIso (comparison f A B) :=
  comparison_isIso f A B

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` given by the canonical morphism. -/
noncomputable def pullbackTensorIsoApp (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackFunctor f).obj A)).obj ((pullbackFunctor f).obj B) :=
  asIso (comparison f A B)

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is given by the canonical morphism. -/
@[simp]
lemma pullbackTensorIsoApp_hom (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackTensorIsoApp f A B).hom = comparison f A B := rfl

end DCAG.RingedSpace
