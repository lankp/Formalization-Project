/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/Tensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.AssociatedSheaf.Free
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Associated sheaves and tensor products

Let `X` be a ringed space and `R → Γ(X, 𝒪)` a homomorphism of rings.  The sheaf associated to an
`R`-module `M` is the sheafification of `U ↦ 𝒪(U) ⊗_R M`.

## Main definitions

* `DCAG.AssociatedSheaf.associatedPresheafTensorIsoAt`: over an open set `U`: `𝒪(U) ⊗_R (M ⊗_R N) ≅
  (𝒪(U) ⊗_R M) ⊗_{𝒪(U)} (𝒪(U) ⊗_R N)`.
* `DCAG.AssociatedSheaf.associatedPresheafTensorIso`: the presheaf associated to `M ⊗_R N` is the
  tensor product of those associated to `M` and `N`.
* `DCAG.AssociatedSheaf.associatedSheafTensorIso`: the sheaf associated to `M ⊗_R N` is the tensor
  product of those associated to `M` and `N`.
* `DCAG.AssociatedSheaf.associatedSheafUnitIso`: the sheaf associated to `R` is the structure sheaf.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective

variable (X : RingedSpace.{u, u})

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- Over an open set `U`: `𝒪(U) ⊗_R (M ⊗_R N) ≅ (𝒪(U) ⊗_R M) ⊗_{𝒪(U)} (𝒪(U) ⊗_R N)`. -/
def associatedPresheafTensorIsoAt (U : Opens X) (M N : ModuleCat.{u} R) :
    (associatedPresheaf X α (M ⊗ N)).obj (op U) ≅
      (PresheafOfModules.tensorObj (O := X.presheaf) (associatedPresheaf X α M)
        (associatedPresheaf X α N)).obj (op U) :=
  letI : Algebra R (X.presheaf.obj (op U)) :=
    ((globalSectionsMap X α).app (op U)).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange R (X.presheaf.obj (op U))
    ((constantModulePresheaf X M).obj (op U))
    ((constantModulePresheaf X N).obj (op U))).toModuleIso

/-- The presheaf associated to `M ⊗_R N` is the tensor product of those associated to `M` and `N`.
-/
def associatedPresheafTensorIso (M N : ModuleCat.{u} R) :
    associatedPresheaf X α (M ⊗ N) ≅
      PresheafOfModules.tensorObj (O := X.presheaf) (associatedPresheaf X α M)
        (associatedPresheaf X α N) := by
  refine PresheafOfModules.isoMk (fun U ↦ associatedPresheafTensorIsoAt X α U.unop M N)
    (fun {U V} i ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg (fun t ↦ t + _) hx).trans
      ((congrArg (fun t ↦ _ + t) hy).trans (map_add _ x y).symm))
  | tmul a z =>
    let := ((globalSectionsMap X α).app U).hom.toAlgebra
    let : Module ↑((constantRingPresheaf X R).obj U) (TensorProduct R M N) :=
      inferInstanceAs (Module ↑((constantRingPresheaf X R).obj U)
        ↑((constantModulePresheaf X (M ⊗ N)).obj U))
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      exact ((congrArg _ (TensorProduct.tmul_add a z w)).trans ((map_add _ _ _).trans
        ((congrArg (fun t ↦ t + _) hz).trans ((congrArg (fun t ↦ _ + t) hw).trans
          (map_add _ _ _).symm)))).trans (congrArg _ (TensorProduct.tmul_add a z w)).symm
    | tmul m n =>
      let : Algebra R (X.presheaf.obj V) := ((globalSectionsMap X α).app V).hom.toAlgebra
      have h : (X.presheaf.map i).hom (1 : X.presheaf.obj U) = 1 := map_one _
      with_unfolding_all exact congrArg (fun b : X.presheaf.obj V ↦
        TensorProduct.tmul (X.presheaf.obj V)
          (TensorProduct.tmul R ((X.presheaf.map i).hom a) m)
          (TensorProduct.tmul R b n)) h.symm

/-- The sheaf associated to `M ⊗_R N` is the tensor product of those associated to `M` and `N`. -/
@[stacks 01I8 "construction (3) commutes with the tensor product, on an arbitrary ringed space"]
def associatedSheafTensorIso (M N : ModuleCat.{u} R) :
    associatedSheaf X α (M ⊗ N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) (structureSheafRing X).property⟩).obj
        (associatedSheaf X α M)).obj (associatedSheaf X α N) :=
  (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property).mapIso (associatedPresheafTensorIso X α M N) ≪≫
    DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso X.presheaf
      (structureSheafRing X).property (associatedPresheaf X α M) (associatedPresheaf X α N) ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) (structureSheafRing X).property⟩
      (associatedSheaf X α M) (associatedSheaf X α N)).symm

/-- The sheaf associated to `R` is the structure sheaf. -/
@[stacks 01BH "construction (3) at the base ring is the structure sheaf"]
def associatedSheafUnitIso :
    associatedSheaf X α (ModuleCat.of R R) ≅
      SheafOfModules.unit (structureSheafRing X) :=
  ((associatedSheafFunctor.{u, u} X α).mapIso
        (Finsupp.uniqueLinearEquiv R R (PUnit.unit : PUnit.{u + 1})).toModuleIso).symm ≪≫
      (freeIsoAssociatedSheaf X α PUnit.{u + 1}).symm ≪≫
    DCAG.SheafOfModules.Site.freePUnitIso

end DCAG.AssociatedSheaf

end
