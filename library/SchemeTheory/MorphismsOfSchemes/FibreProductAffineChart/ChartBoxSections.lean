/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/ChartBoxProductOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.CommutativeAlgebra.TensorProduct.PushoutAction
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections

/-!
# Global sections of `ℱ ⊠ 𝒢` on a chart of a fibre product

Let `c` be a chart of `X ×_S Y` with affine opens `U` of `X` and `V` of `Y` over an affine open `W`
of `S`. For quasi-coherent `ℱ` and `𝒢`, the global sections of the pullback of `ℱ ⊠ 𝒢` to the chart
are `Γ(Spec Γ(X, U), ℱ) ⊗ Γ(Spec Γ(Y, V), 𝒢)` over `Γ(S, W)`.

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.boxSectionsEquiv`: this isomorphism, linear over `Γ(X, U) ⊗
  Γ(Y, V)`.

## References

* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct TopologicalSpace
open CommRingCat

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

namespace DCAG.FibreProductAffineChart

open _root_.AlgebraicGeometry RingHomClass

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

/-! ### The first factor -/

section Left

variable [Algebra Γ(S, c.base) Γ(X, c.left)]
  (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
variable (F : X.Modules)

/-- The module structure over `Γ(X, U)` of the global sections of the pullback of `ℱ` to `Spec Γ(X,
U)`. -/
@[instance_reducible]
noncomputable def leftModuleAlg :
    Module Γ(X, c.left) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  Module.compHom _ (Scheme.ΓSpecIso (.of Γ(X, c.left))).inv.hom

attribute [local instance] leftModuleAlg

/-- The module structure over `Γ(S, W)` of the global sections of the pullback of `ℱ` to `Spec Γ(X,
U)`. -/
@[instance_reducible]
noncomputable def leftModuleBase :
    Module Γ(S, c.base) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  Module.compHom _ (algebraMap Γ(S, c.base) Γ(X, c.left))

attribute [local instance] leftModuleBase

/-- The action of `Γ(S, W)` on the global sections over `Spec Γ(X, U)` is that of its image in `Γ(X,
U)`. -/
theorem leftTower :
    IsScalarTower Γ(S, c.base) Γ(X, c.left)
      Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] leftTower

variable (F' : X.Modules) [F.IsQuasicoherent] (k : ℕ)

include hl in
/-- The composite `Spec Γ(X, U) ⟶ X ⟶ S` factors through `Spec Γ(S, W)`. -/
theorem fromSpecLeft_comp_eq :
    c.fromSpecLeft ≫ a =
      Spec.map (ofHom (algebraMap Γ(S, c.base) Γ(X, c.left))) ≫ c.fromSpecBase := by
  rw [hl]; exact c.specMap_leftHom_fromSpec.symm

end Left

/-! ### The second factor -/

section Right

variable [Algebra Γ(S, c.base) Γ(Y, c.right)] (G : Y.Modules)

/-- The module structure over `Γ(Y, V)` of the global sections of the pullback of `𝒢` to `Spec Γ(Y,
V)`. -/
@[instance_reducible]
noncomputable def rightModuleAlg :
    Module Γ(Y, c.right) Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  Module.compHom _ (Scheme.ΓSpecIso (.of Γ(Y, c.right))).inv.hom

attribute [local instance] rightModuleAlg

/-- The module structure over `Γ(S, W)` of the global sections of the pullback of `𝒢` to `Spec Γ(Y,
V)`. -/
@[instance_reducible]
noncomputable def rightModuleBase :
    Module Γ(S, c.base) Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  Module.compHom _ (algebraMap Γ(S, c.base) Γ(Y, c.right))

attribute [local instance] rightModuleBase

/-- The action of `Γ(S, W)` on the global sections over `Spec Γ(Y, V)` is that of its image in `Γ(Y,
V)`. -/
theorem rightTower :
    IsScalarTower Γ(S, c.base) Γ(Y, c.right)
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] rightModuleAlg rightModuleBase rightTower

variable (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)

include hr in
/-- The composite `Spec Γ(Y, V) ⟶ Y ⟶ S` factors through `Spec Γ(S, W)`. -/
theorem fromSpecRight_comp_eq :
    c.fromSpecRight ≫ b =
      Spec.map (ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right))) ≫ c.fromSpecBase := by
  rw [hr]; exact c.specMap_rightHom_fromSpec.symm

end Right

/-! ### The chart -/

section Box

attribute [local instance] leftModuleAlg leftModuleBase leftTower
attribute [local instance] rightModuleAlg rightModuleBase rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower

variable [Algebra Γ(S, c.base) Γ(X, c.left)] [Algebra Γ(S, c.base) Γ(Y, c.right)]
  (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
  (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)

/-- The affine chart `Spec (Γ(X, U) ⊗ Γ(Y, V)) ⟶ X ×_S Y` of a chart `c`. -/
noncomputable abbrev chartAffine :
    Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))) ⟶ pullback a b :=
  affineChart a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
    c.fromSpecLeft c.fromSpecRight c.fromSpecBase
    (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm

/-- The module structure over `Γ(X, U) ⊗ Γ(Y, V)` of the global sections of the pullback of `ℳ` to
the chart. -/
@[instance_reducible]
noncomputable def boxModuleAlg (M : (pullback a b).Modules) :
    Module (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  Module.compHom _
    (Scheme.ΓSpecIso (.of (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right)))).inv.hom

attribute [local instance] boxModuleAlg

/-- The module structure over `Γ(Y, V)` of the global sections of the pullback of `ℳ` to the chart.
-/
@[instance_reducible]
noncomputable def boxModuleBase (M : (pullback a b).Modules) :
    Module Γ(Y, c.right)
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  Module.compHom _
    (algebraMap Γ(Y, c.right) (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right)))

attribute [local instance] boxModuleBase

/-- The action of `Γ(Y, V)` on the global sections over the chart is that of its image in `Γ(X, U) ⊗
Γ(Y, V)`. -/
theorem boxTower (M : (pullback a b).Modules) :
    IsScalarTower Γ(Y, c.right) (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] boxTower

variable (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The isomorphism of the global sections of the pullback of `ℱ ⊠ 𝒢` to the chart with the tensor
product of the base changes of the global sections over the two factors. -/
noncomputable def boxSectionsIso :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
        (externalTensorProduct a b F G)) ≅
      MonoidalCategory.tensorObj
        ((ModuleCat.extendScalars
          (chartInclLeft Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)).hom).obj
          (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecLeft).obj F)))
        ((ModuleCat.extendScalars
          (chartInclRight Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)).hom).obj
          (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecRight).obj G))) :=
  moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.pullbackCongr (c.specIso_inv_ι hl hr)).app
        (externalTensorProduct a b F G)) ≪≫
    chartExternalTensorSectionsIso a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
      c.fromSpecLeft c.fromSpecRight c.fromSpecBase
      (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm F G

/-- The isomorphism of the global sections of the pullback of `ℱ ⊠ 𝒢` to the chart with the tensor
product over `Γ(S, W)` of the global sections over the two factors ([Stacks, Tag 0G46]). -/
@[stacks 0G46 "sections of the external tensor product over an affine chart"]
noncomputable def boxSectionsEquiv :
    Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
        (externalTensorProduct a b F G), ⊤)
      ≃ₗ[Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right)]
      (Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) ⊗[Γ(S, c.base)]
        Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤)) :=
  (((c.boxSectionsIso hl hr F G) ≪≫
      MonoidalCategory.tensorIso
        (DCAG.TensorProductPushout.extendScalarsObjIso
          (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
          (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecLeft).obj F)))
        (DCAG.TensorProductPushout.extendScalarsObjIso
          (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
          (moduleSpecΓFunctor.obj
            ((Scheme.Modules.pullback c.fromSpecRight).obj G)))).toLinearEquiv).trans
    (DCAG.TensorProductPushout.cancelBaseChangePushout Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
      Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤)
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤))

/-- The definition of `boxSectionsIso`. -/
theorem boxSectionsIso_eq :
    c.boxSectionsIso hl hr F G =
      moduleSpecΓFunctor.mapIso
        ((Scheme.Modules.pullbackCongr (c.specIso_inv_ι hl hr)).app
          (externalTensorProduct a b F G)) ≪≫
      chartExternalTensorSectionsIso a b Γ(S, c.base) Γ(X, c.left)
        Γ(Y, c.right) c.fromSpecLeft c.fromSpecRight c.fromSpecBase
        (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm F G := rfl

/-- The definition of `boxSectionsEquiv`. -/
theorem boxSectionsEquiv_apply (z : Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
      (externalTensorProduct a b F G), ⊤)) :
    c.boxSectionsEquiv hl hr F G z =
      DCAG.TensorProductPushout.cancelBaseChangePushout Γ(S, c.base) Γ(X, c.left)
        Γ(Y, c.right) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤)
        Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤)
        ((c.boxSectionsIso hl hr F G ≪≫
          MonoidalCategory.tensorIso
            (DCAG.TensorProductPushout.extendScalarsObjIso
              (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
              (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecLeft).obj F)))
            (DCAG.TensorProductPushout.extendScalarsObjIso
              (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
              (moduleSpecΓFunctor.obj
                ((Scheme.Modules.pullback c.fromSpecRight).obj G)))).hom z) := rfl

end Box

end Chart

end DCAG.FibreProductAffineChart
