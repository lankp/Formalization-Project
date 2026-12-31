/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.Duality
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.UnitStalk

/-!
# Morphisms out of a finite locally free module as global sections of a tensor product

Let `W` be a scheme, `P` a finite locally free `𝒪_W`-module and `ℱ` an `𝒪_W`-module. Then
`Hom_{𝒪_W}(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)`, where the global sections are the morphisms out of the structure
sheaf. For `P = ℰ ⊠ 𝒢` on `X ×_S Y` the dual is `ℰ^∨ ⊠ 𝒢^∨`.

## Main definitions

* `AlgebraicGeometry.dualTensorHomEquiv`: `Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` for finite locally free `P`.
* `AlgebraicGeometry.externalTensorDualTensorHomEquiv`:
  `Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))` for finite locally free `ℰ` and `𝒢`.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FA7](https://stacks.math.columbia.edu/tag/0FA7)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

/-- `Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` for a finite locally free `P`: the hom-set bijection of the exact
pairing between `P` and `P^∨`, at the unit object. -/
def dualTensorHomEquiv (W : Scheme.{u}) (P F : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) :
    (P ⟶ F) ≃ (DCAG.UnitStalk.unitModule W ⟶
      Scheme.Modules.tensorObjRingedSpace W F (dualSheaf P)) :=
  (Iso.homFromEquiv (λ_ P)).symm.trans
    (@tensorRightHomEquiv W.Modules _ (onSpaceModulesMonoidal W) (𝟙_ W.Modules) P (dualSheaf P) F
      (dualSheafExactPairing W P hP))

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- `Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))` for finite locally free `ℰ` and `𝒢`. -/
def externalTensorDualTensorHomEquiv (E : X.Modules) (G : Y.Modules)
    (F : (Limits.pullback f g).Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    (externalTensorProduct f g E G ⟶ F) ≃
      (DCAG.UnitStalk.unitModule (Limits.pullback f g) ⟶
        Scheme.Modules.tensorObjRingedSpace (Limits.pullback f g) F
          (externalTensorProduct f g (dualSheaf E) (dualSheaf G))) :=
  (dualTensorHomEquiv (Limits.pullback f g) (externalTensorProduct f g E G) F
      (isFiniteLocallyFree_externalTensorProduct f g E G hE hG)).trans
    (Iso.homToEquiv
      ((MonoidalCategory.whiskerLeftIso F (externalTensorProductDualIso f g E G hE hG))))

/-- The dual of a finite locally free module is finite locally free ([Stacks, Tag 0FA7]). -/
theorem isFiniteLocallyFree_dualSheaf' {W : Scheme.{u}} (P : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) :
    IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) (dualSheaf P) :=
  (isFiniteLocallyFree_iff_algebraicGeometry (dualSheaf P)).2
    (DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf P
      ((isFiniteLocallyFree_iff_algebraicGeometry P).1 hP))

end AlgebraicGeometry
