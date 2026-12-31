/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/BoxProductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import SchemeTheory.ConstructionsOfSchemes.FibreProductAffineChart.Basic
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections

/-!
# Global sections of `ℱ ⊠ 𝒢` on an affine chart of a fibre product

Let `Spec (A ⊗[R] B) ⟶ X ×_S Y` be the affine chart of morphisms `u : Spec A ⟶ X` and `v : Spec B ⟶
Y` over `Spec R ⟶ S`, and let `ℱ` and `𝒢` be quasi-coherent. The global sections of the pullback of
`ℱ ⊠ 𝒢` are the tensor product over `A ⊗[R] B` of the base changes of `Γ(Spec A, u^* ℱ)` and `Γ(Spec
B, v^* 𝒢)`.

## Main definitions

* `DCAG.FibreProductAffineChart.chartPullbackExternalTensorIso`: the pullback of `ℱ ⊠ 𝒢` as a tensor
  product.
* `DCAG.FibreProductAffineChart.chartExternalTensorSectionsIso`: the isomorphism of global sections.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback

namespace DCAG.FibreProductAffineChart

universe u

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
  (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y) (w : Spec (.of R) ⟶ S)
  (hu : Spec.map (ofHom (algebraMap R A)) ≫ w = u ≫ a)
  (hv : Spec.map (ofHom (algebraMap R B)) ≫ w = v ≫ b)

/-- The map `A ⟶ A ⊗[R] B`, `a ↦ a ⊗ 1`. -/
abbrev chartInclLeft : CommRingCat.of A ⟶ CommRingCat.of (A ⊗[R] B) :=
  ofHom (algebraMap A (A ⊗[R] B))

/-- The map `B ⟶ A ⊗[R] B`, `b ↦ 1 ⊗ b`. -/
abbrev chartInclRight : CommRingCat.of B ⟶ CommRingCat.of (A ⊗[R] B) :=
  ofHom (R := B) (S := A ⊗[R] B) (toRingHom Algebra.TensorProduct.includeRight)

/-- The two components of an affine chart agree over `S`. -/
theorem affineChart_comp_comm :
    (affineChart a b R A B u v w hu hv ≫ pullback.fst a b) ≫ a =
      (affineChart a b R A B u v w hu hv ≫ pullback.snd a b) ≫ b := by
  rw [Category.assoc, Category.assoc, pullback.condition]

/-- An affine chart is the morphism to `X ×_S Y` with its two components. -/
theorem lift_affineChart :
    pullback.lift (affineChart a b R A B u v w hu hv ≫ pullback.fst a b)
      (affineChart a b R A B u v w hu hv ≫ pullback.snd a b)
      (affineChart_comp_comm a b R A B u v w hu hv) = affineChart a b R A B u v w hu hv :=
  pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

variable (F : X.Modules) (G : Y.Modules)

/-- The isomorphism of the pullback of `ℱ ⊠ 𝒢` to `Spec (A ⊗[R] B)` with the tensor product of the
pullbacks of `u^* ℱ` and `v^* 𝒢`. -/
def chartPullbackExternalTensorIso :
    (Scheme.Modules.pullback (affineChart a b R A B u v w hu hv)).obj
        (externalTensorProduct a b F G) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨(((Spec (CommRingCat.of (A ⊗[R] B))).toRingedSpace)).presheaf,
            (((Spec (CommRingCat.of (A ⊗[R] B))).toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback (Spec.map (chartInclLeft R A B))).obj
            ((Scheme.Modules.pullback u).obj F)))).obj
        (((Scheme.Modules.pullback (Spec.map (chartInclRight R A B))).obj
          ((Scheme.Modules.pullback v).obj G)))) :=
  (Scheme.Modules.pullbackCongr (lift_affineChart a b R A B u v w hu hv).symm).app _ ≪≫
    externalTensorProductPullbackLiftIso a b _ _ _ F G ≪≫
    tensorSheafMapIso
      (pullbackCompCongrIso _ u (affineChart_fst a b R A B u v w hu hv).symm F).symm
      (pullbackCompCongrIso _ v (affineChart_snd a b R A B u v w hu hv).symm G).symm

section Aux

variable {A' B' T : CommRingCat.{u}} (φ : A' ⟶ T) (ψ : B' ⟶ T)
  (P : (Spec A').Modules) (Q : (Spec B').Modules) [P.IsQuasicoherent] [Q.IsQuasicoherent]

/-- For quasi-coherent modules `𝒫` on `Spec A'` and `𝒬` on `Spec B'` and ring maps to `T`, the
global sections of the tensor product of the pullbacks to `Spec T` are the tensor product over `T`
of the base changes of the global sections. -/
def tensorPullbackSectionsIso :
    moduleSpecΓFunctor.obj (TildeTensor.modTensor
        ((Scheme.Modules.pullback (Spec.map φ)).obj P)
        ((Scheme.Modules.pullback (Spec.map ψ)).obj Q)) ≅
      MonoidalCategory.tensorObj
        ((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj P))
        ((ModuleCat.extendScalars ψ.hom).obj (moduleSpecΓFunctor.obj Q)) :=
  (TildeTensor.gammaTensorEquiv _ _).symm.toModuleIso ≪≫
    MonoidalCategory.tensorIso (quasicoherentPullbackSectionsIso A' T φ P).symm
      (quasicoherentPullbackSectionsIso B' T ψ Q).symm

end Aux

/-- For quasi-coherent `ℱ` and `𝒢`, the isomorphism of the global sections of the pullback of `ℱ ⊠
𝒢` to `Spec (A ⊗[R] B)` with the tensor product of the base changes of `Γ(Spec A, u^* ℱ)` and
`Γ(Spec B, v^* 𝒢)`. -/
def chartExternalTensorSectionsIso [F.IsQuasicoherent] [G.IsQuasicoherent] :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (affineChart a b R A B u v w hu hv)).obj
        (externalTensorProduct a b F G)) ≅
      MonoidalCategory.tensorObj
        ((ModuleCat.extendScalars (chartInclLeft R A B).hom).obj
          (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback u).obj F)))
        ((ModuleCat.extendScalars (chartInclRight R A B).hom).obj
          (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback v).obj G))) :=
  moduleSpecΓFunctor.mapIso (chartPullbackExternalTensorIso a b R A B u v w hu hv F G) ≪≫
    tensorPullbackSectionsIso (chartInclLeft R A B) (chartInclRight R A B)
      ((Scheme.Modules.pullback u).obj F) ((Scheme.Modules.pullback v).obj G)

end DCAG.FibreProductAffineChart
