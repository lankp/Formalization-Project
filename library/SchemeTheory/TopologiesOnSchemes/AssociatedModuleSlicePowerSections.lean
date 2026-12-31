/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleSlicePowerSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleOnTheSlice
public import SchemeTheory.TopologiesOnSchemes.CoordinateAlgebraComparison

/-!
# The associated module on the powers of an object of an affine slice

Let `S` be a scheme, `F` a quasi-coherent `𝒪_S`-module, `U` an object of `Over S` with affine total
space, and `M` the sections over `U` of the associated module `Fᵃ`. If the fibre powers over `U` of
an object `Y` of `Over U` are affine, the cosimplicial `Γ(U.left, 𝒪)`-module of sections of `Fᵃ` on
them is `Γ(Y^{•}, 𝒪) ⊗ M`.

## Main definitions

* `AlgebraicGeometry.powerSectionsSliceAssociatedModuleIso`: this isomorphism.
* `DCAG.ModuleCatSites.natIsoOfForget₂`: a natural isomorphism of functors to `ModuleCat R` from one
  of the underlying functors to abelian groups that commutes with the action of `R`.

## Main results

* `DCAG.Sites.tensorToSectionsApp_comp_smul`: the comparison `Γ(Z, 𝒪) ⊗ M ⟶ Fᵃ(Z)` is linear over
  `Γ(U.left, 𝒪)`.

## Implementation notes

The linearity is stated with `ModuleCat.smul`: instance search does not find the two actions at the
spellings of the carriers.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct

universe v u u₁ v₁

namespace DCAG.ModuleCatSites

/-- A natural isomorphism of functors to `ModuleCat R`, from an isomorphism of the underlying
functors to abelian groups whose components commute with the action of `R`. -/
def natIsoOfForget₂ {R : Type u} [Ring R] {J : Type u₁} [Category.{v₁} J]
    {X Y : J ⥤ ModuleCat.{v} R}
    (α : X ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      Y ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    (hα : ∀ (j : J) (r : R),
      α.hom.app j ≫ ((Y.obj j).smul r).asHom = ((X.obj j).smul r).asHom ≫ α.hom.app j) :
    X ≅ Y :=
  NatIso.ofComponents (fun j ↦ ModuleCat.isoMk (α.app j) (hα j)) (by
    intro i j f
    apply (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map_injective
    rw [Functor.map_comp, Functor.map_comp, ModuleCat.isoMk_hom, ModuleCat.isoMk_hom,
      ModuleCat.forget₂_map_homMk, ModuleCat.forget₂_map_homMk]
    exact α.hom.naturality f)

end DCAG.ModuleCatSites

namespace DCAG.Sites

open _root_.AlgebraicGeometry

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (U : Over S)

/-- The sections of `Fᵃ` over an object of `Over S` are a module over its coordinate ring:
`DCAG.Sites.instModuleCoeffSections` for the identity functor, which instance search does not
unfold. -/
instance instModuleCoeffSectionsId (X : Over S) :
    Module (Γ(X.left, ⊤) : Type u)
      ((associatedPresheaf S F (𝟭 (Over S))).obj (op X) : Type u) :=
  instModuleCoeffSections S F (𝟭 (Over S)) X

omit [F.IsQuasicoherent] in
/-- The comparison `Γ(Z, 𝒪) ⊗ Fᵃ(U) ⟶ Fᵃ(Z)` is linear over `Γ(U.left, 𝒪)`. -/
theorem tensorToSectionsApp_comp_smul (Z : (Over U)ᵒᵖ) (r : (Γ(U.left, ⊤) : Type u)) :
    tensorToSectionsApp S F (𝟭 (Over S)) U Z ≫ ((sliceAssociatedModuleCatObj F U Z).smul r).asHom =
      (((DCAG.Descent.amitsurCoefficients.{u, u, u} (Γ(U.left, ⊤) : Type u)
          (coeffModule S F (𝟭 (Over S)) U)).obj
        ((gammaAlg S (𝟭 (Over S)) U).obj Z)).smul r).asHom ≫
        tensorToSectionsApp S F (𝟭 (Over S)) U Z := by
  apply AddCommGrpCat.hom_ext
  refine addHom_ext_tmul (Rr := ULift.{u} (coeffBase S (𝟭 (Over S)) U))
    (Mm := (((gammaAlg S (𝟭 (Over S)) U).obj Z : CommAlgCat.{u} _) : Type u))
    (Nn := coeffModule S F (𝟭 (Over S)) U)
    (Pp := ((associatedPresheaf S F (𝟭 (Over S))).obj (op Z.unop.left) : Type u))
    (fun a m ↦ ?_)
  let c : ULift.{u} (coeffBase S (𝟭 (Over S)) U) := .up r
  exact ((mul_smul
      (algebraMap _ (((gammaAlg S (𝟭 (Over S)) U).obj Z : CommAlgCat.{u} _) : Type u) c)
    a (coeffRestrict S F (𝟭 (Over S)) U Z m)).symm.trans
      (congrArg (· • coeffRestrict S F (𝟭 (Over S)) U Z m) (Algebra.smul_def c a).symm))

end DCAG.Sites

namespace AlgebraicGeometry

open DCAG.Sites

/-- The comparison `Γ(Z, 𝒪) ⊗ Fᵃ(U) ⟶ Fᵃ(Z)` on the powers of an object `Y` over `U`, as a morphism
of cosimplicial abelian groups. -/
def powerSectionsTensorToSections (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
    (U : Over S) (Y : Over U) :
    (DCAG.CechSite.powerSections Y (gammaAlg S (𝟭 (Over S)) U) ⋙
          DCAG.Descent.amitsurCoefficients.{u, u, u} (Γ(U.left, ⊤) : Type u)
            (coeffModule S F (𝟭 (Over S)) U)) ⋙
        forget₂ (ModuleCat.{u} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{u} ⟶
      DCAG.CechSite.powerSections Y (sliceAssociatedModuleCat F U) ⋙
        forget₂ (ModuleCat.{u} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{u} :=
  Functor.whiskerLeft (cechNerveTerminalFrom Y).rightOp (tensorToSections S F (𝟭 (Over S)) U)

/-- If the powers of `Y` are affine, the comparison on them is an isomorphism. -/
def powerSectionsTensorToSectionsIso (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] (U : Over S) [IsAffine U.left] (Y : Over U)
    (hY : ∀ n : SimplexCategory,
      IsAffine ((cechNerveTerminalFrom Y).obj (Opposite.op n)).left.left) :
    (DCAG.CechSite.powerSections Y (gammaAlg S (𝟭 (Over S)) U) ⋙
          DCAG.Descent.amitsurCoefficients.{u, u, u} (Γ(U.left, ⊤) : Type u)
            (coeffModule S F (𝟭 (Over S)) U)) ⋙
        forget₂ (ModuleCat.{u} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{u} ≅
      DCAG.CechSite.powerSections Y (sliceAssociatedModuleCat F U) ⋙
        forget₂ (ModuleCat.{u} (Γ(U.left, ⊤) : Type u)) AddCommGrpCat.{u} := by
  have hU : IsAffine ((𝟭 (Over S)).obj U).left := inferInstanceAs (IsAffine U.left)
  have h : ∀ n : SimplexCategory,
      IsIso ((powerSectionsTensorToSections S F U Y).app n) := fun n ↦ by
    have hn : IsAffine ((𝟭 (Over S)).obj
        ((cechNerveTerminalFrom Y).obj (Opposite.op n)).left).left :=
      inferInstanceAs (IsAffine ((cechNerveTerminalFrom Y).obj (Opposite.op n)).left.left)
    exact isIso_tensorToSectionsApp S F (𝟭 (Over S)) U
      (Opposite.op ((cechNerveTerminalFrom Y).obj (Opposite.op n)))
  have : IsIso (powerSectionsTensorToSections S F U Y) :=
    NatIso.isIso_of_isIso_app _
  exact asIso (powerSectionsTensorToSections S F U Y)

/-- If the powers over `U` of an object `Y` of `Over U` are affine, the cosimplicial `Γ(U.left,
𝒪)`-module of sections of `Fᵃ` on them is `Γ(Y^{•}, 𝒪) ⊗ Fᵃ(U)`. -/
def powerSectionsSliceAssociatedModuleIso (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] (U : Over S) [IsAffine U.left] (Y : Over U)
    (hY : ∀ n : SimplexCategory,
      IsAffine ((CategoryTheory.cechNerveTerminalFrom Y).obj (Opposite.op n)).left.left) :
    DCAG.CechSite.powerSections Y (DCAG.Sites.sliceAssociatedModuleCat F U) ≅
      DCAG.CechSite.powerSections Y ((overAffineAlgΓ U).leftOp) ⋙
        DCAG.Descent.amitsurCoefficients.{u, u, u} (Γ(U.left, ⊤) : Type u)
          (DCAG.Sites.coeffModule S F (𝟭 (Over S)) U) :=
  (DCAG.ModuleCatSites.natIsoOfForget₂ (powerSectionsTensorToSectionsIso S F U Y hY)
        (fun n r ↦ tensorToSectionsApp_comp_smul S F U
          (Opposite.op ((cechNerveTerminalFrom Y).obj (Opposite.op n))) r)).symm ≪≫
    powerSectionsAmitsurCoefficientsIso U Y (coeffModule S F (𝟭 (Over S)) U)

end AlgebraicGeometry
