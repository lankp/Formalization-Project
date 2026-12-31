/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/MixedTensorRingULift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import SchemeTheory.Descent.RingUniverseLift

/-!
# Raising the universe of the coefficient rings commutes with the tensor product

Let `M` and `N` be modules over a commutative ring `A`. There is a canonical isomorphism
`ULift M ⊗[ULift A] ULift N ≅ ULift (M ⊗[A] N)`, linear over `ULift A`. It is natural, so that the
objectwise tensor product of presheaves of modules commutes with raising the universe of the
coefficient rings.

## Main definitions

* `TensorProduct.ringULiftEquiv`: the isomorphism for modules.
* `DCAG.Modules.tensorPresheafRingULiftDownIso`: the isomorphism for presheaves of modules.
* `PresheafOfModules.uliftSectionsCompIso`: the composite of two universe lifts of the sections of a
  presheaf of modules is a universe lift.

## References

* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory TensorProduct
open DCAG (ringPresheaf)

universe so sm r w m n d c

namespace TensorProduct

variable (A : Type r) [CommRing A] (M : Type m) [AddCommGroup M] [Module A M]
  (N : Type n) [AddCommGroup N] [Module A N]

/-- The homomorphism from the tensor product of the universe lifts to the universe lift of the
tensor product, `ULift.up x ⊗ ULift.up y ↦ ULift.up (x ⊗ y)`. -/
noncomputable def ringULiftHom :
    (ULift.{max d n} M ⊗[ULift.{c} A] ULift.{max d m} N) →ₗ[ULift.{c} A]
      ULift.{d} (M ⊗[A] N) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ULift.{c} A) (fun x y ↦ ULift.up (x.down ⊗ₜ[A] y.down))
      (fun _ _ _ ↦ congrArg ULift.up (TensorProduct.add_tmul _ _ _))
      (fun s x y ↦ congrArg ULift.up (TensorProduct.smul_tmul' s.down x.down y.down))
      (fun _ _ _ ↦ congrArg ULift.up (TensorProduct.tmul_add _ _ _))
      (fun s x y ↦ congrArg ULift.up (TensorProduct.tmul_smul s.down x.down y.down)))

/-- The homomorphism `ringULiftHom` maps `ULift.up x ⊗ ULift.up y` to `ULift.up (x ⊗ y)`. -/
theorem ringULiftHom_tmul (x : M) (y : N) :
    ringULiftHom.{r, m, n, d, c} A M N ((ULift.up.{max d n} x : ULift.{max d n} M) ⊗ₜ[ULift.{c} A]
      (ULift.up.{max d m} y : ULift.{max d m} N)) = ULift.up.{d} (x ⊗ₜ[A] y) :=
  rfl

/-- The homomorphism of additive groups `x ⊗ y ↦ ULift.up x ⊗ ULift.up y`. -/
noncomputable def ringULiftInvAddHom :
    (M ⊗[A] N) →+ (ULift.{max d n} M ⊗[ULift.{c} A] ULift.{max d m} N) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
        (fun y ↦ (ULift.up.{max d n} x : ULift.{max d n} M) ⊗ₜ[ULift.{c} A]
          (ULift.up.{max d m} y : ULift.{max d m} N))
        (fun _ _ ↦ TensorProduct.tmul_add _ _ _))
      (fun _ _ ↦ by ext y; exact TensorProduct.add_tmul _ _ _))
    (fun s _ _ ↦ TensorProduct.smul_tmul (ULift.up.{c} s) _ _)

/-- The homomorphism `ringULiftInvAddHom` maps `x ⊗ y` to `ULift.up x ⊗ ULift.up y`. -/
theorem ringULiftInvAddHom_tmul (x : M) (y : N) :
    ringULiftInvAddHom.{r, m, n, d, c} A M N (x ⊗ₜ[A] y) =
      (ULift.up.{max d n} x : ULift.{max d n} M) ⊗ₜ[ULift.{c} A]
        (ULift.up.{max d m} y : ULift.{max d m} N) :=
  rfl

/-- The homomorphism `ringULiftInvAddHom` is semilinear. -/
theorem ringULiftInvAddHom_smul (s : A) (z : M ⊗[A] N) :
    ringULiftInvAddHom.{r, m, n, d, c} A M N (s • z) =
      (ULift.up.{c} s) • ringULiftInvAddHom.{r, m, n, d, c} A M N z := by
  refine TensorProduct.inductionOn z (fun x y ↦ ?_) (fun p q hp hq ↦ ?_)
  · rw [TensorProduct.smul_tmul', ringULiftInvAddHom_tmul, ringULiftInvAddHom_tmul]
    exact TensorProduct.smul_tmul' (ULift.up.{c} s) (ULift.up.{max d n} x) (ULift.up.{max d m} y)
  · rw [smul_add, map_add, map_add, hp, hq, smul_add]

/-- The homomorphism `ringULiftHom` is a left inverse of `ringULiftInvAddHom`. -/
theorem ringULiftHom_ringULiftInvAddHom (z : M ⊗[A] N) :
    ringULiftHom.{r, m, n, d, c} A M N (ringULiftInvAddHom.{r, m, n, d, c} A M N z) =
      ULift.up.{d} z := by
  refine TensorProduct.inductionOn z (fun x y ↦ ?_)
    (fun p q hp hq ↦ ?_)
  · rw [ringULiftInvAddHom_tmul, ringULiftHom_tmul]
  · exact (congrArg _ (map_add _ p q)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hp hq))

/-- The homomorphism `ringULiftInvAddHom`, as a linear map over the universe lift of the ring. -/
noncomputable def ringULiftInv :
    ULift.{d} (M ⊗[A] N) →ₗ[ULift.{c} A]
      (ULift.{max d n} M ⊗[ULift.{c} A] ULift.{max d m} N) where
  toFun z := ringULiftInvAddHom.{r, m, n, d, c} A M N z.down
  map_add' _ _ := map_add _ _ _
  map_smul' s z := ringULiftInvAddHom_smul.{r, m, n, d, c} A M N s.down z.down

/-- The tensor product of the universe lifts of two modules over the universe lift of the ring is
the universe lift of their tensor product. -/
noncomputable def ringULiftEquiv :
    (ULift.{max d n} M ⊗[ULift.{c} A] ULift.{max d m} N) ≃ₗ[ULift.{c} A]
      ULift.{d} (M ⊗[A] N) :=
  LinearEquiv.ofLinearMap (ringULiftHom.{r, m, n, d, c} A M N)
    (ringULiftInv.{r, m, n, d, c} A M N)
    (LinearMap.ext fun z ↦ ringULiftHom_ringULiftInvAddHom.{r, m, n, d, c} A M N z.down)
    (TensorProduct.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl))

end TensorProduct

namespace PresheafOfModules

variable {C : Type so} [Category.{sm} C] {R₀ : Cᵒᵖ ⥤ RingCat.{r}}

/-- The composite of two universe lifts of the sections of a presheaf of modules, the second to a
universe that contains the first, is the second. -/
noncomputable def uliftSectionsCompIso (P : PresheafOfModules.{m} R₀) :
    (P.uliftSections.{n}).uliftSections.{max d n} ≅ P.uliftSections.{max d n} :=
  isoMk (fun X ↦ (ULift.moduleEquiv (R := R₀.obj X) (M := ULift.{n} (P.obj X))).trans
      (ULift.moduleEquiv.trans
        (ULift.moduleEquiv (R := R₀.obj X) (M := P.obj X)).symm) |>.toModuleIso)
    (by intro X Y f; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

end PresheafOfModules

namespace DCAG.Modules

attribute [local implicit_reducible] ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' PresheafOfModules.presheaf
  presheafRingULiftDown presheafRingULiftDownObj presheafRingULiftUp presheafRingULiftUpObj
  PresheafOfModules.ofPresheaf PresheafOfModules.uliftSections


variable {C : Type so} [Category.{sm} C] (𝒪 : Cᵒᵖ ⥤ CommRingCat.{r})
  (F : PresheafOfModules.{m} (ringPresheaf 𝒪))
  (G : PresheafOfModules.{n} (ringPresheaf 𝒪))

/-- The objectwise tensor product of the universe lifts of two presheaves of modules over the
universe lift of the structure presheaf. -/
noncomputable abbrev tensorPresheafRingULift : PresheafOfModules.{max so sm r w m n}
    (ringPresheaf (ringULift.{so, sm, r, max w m n} 𝒪)) :=
  PresheafOfModules.tensorObj (O := ringULift.{so, sm, r, max w m n} 𝒪)
    ((presheafRingULiftUp.{so, sm, r, max w m n, max so sm r w m n} 𝒪).obj
      (F.uliftSections.{max so sm r w n}))
    ((presheafRingULiftUp.{so, sm, r, max w m n, max so sm r w m n} 𝒪).obj
      (G.uliftSections.{max so sm r w m}))

/-- The isomorphism `TensorProduct.ringULiftEquiv` for the sections over an object of the site. -/
noncomputable def tensorRingULiftAppEquiv (X : Cᵒᵖ) :
    ((presheafRingULiftDown.{so, sm, r, max w m n, max so sm r w m n} 𝒪).obj
          (tensorPresheafRingULift.{so, sm, r, w, m, n} 𝒪 F G)).obj X ≃ₗ[
        (ringPresheaf 𝒪).obj X]
      ((PresheafOfModules.tensorObj F G).uliftSections.{max so sm r w}).obj X where
  __ := TensorProduct.ringULiftEquiv.{r, m, n, max so sm r w, max so sm w m n}
    (𝒪.obj X) (F.obj X) (G.obj X)
  map_smul' s x := (TensorProduct.ringULiftEquiv.{r, m, n, max so sm r w, max so sm w m n}
    (𝒪.obj X) (F.obj X) (G.obj X)).map_smul (ULift.up s) x

/-- The isomorphism `tensorRingULiftAppEquiv` in the category of modules. -/
noncomputable def tensorRingULiftAppIso (X : Cᵒᵖ) :
    ((presheafRingULiftDown.{so, sm, r, max w m n, max so sm r w m n} 𝒪).obj
        (tensorPresheafRingULift.{so, sm, r, w, m, n} 𝒪 F G)).obj X ≅
      ((PresheafOfModules.tensorObj F G).uliftSections.{max so sm r w}).obj X :=
  (tensorRingULiftAppEquiv.{so, sm, r, w, m, n} 𝒪 F G X).toModuleIso

/-- The objectwise tensor product of the universe lifts of two presheaves of modules over the
universe lift of the structure presheaf is the universe lift of their objectwise tensor product. -/
noncomputable def tensorPresheafRingULiftDownIso :
    (presheafRingULiftDown.{so, sm, r, max w m n, max so sm r w m n} 𝒪).obj
        (tensorPresheafRingULift.{so, sm, r, w, m, n} 𝒪 F G) ≅
      (PresheafOfModules.tensorObj F G).uliftSections.{max so sm r w} :=
  PresheafOfModules.isoMk (tensorRingULiftAppIso.{so, sm, r, w, m, n} 𝒪 F G) (by
    intro X Y f
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    refine TensorProduct.inductionOn z
      (fun _ _ ↦ rfl) (fun p q hp hq ↦ ?_)
    exact ((map_add _ p q).trans (congrArg₂ (· + ·) hp hq)).trans (map_add _ p q).symm)

end DCAG.Modules

end
