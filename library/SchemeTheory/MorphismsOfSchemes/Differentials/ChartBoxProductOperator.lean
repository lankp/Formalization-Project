/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/ChartBoxProductOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.CommutativeAlgebra.TensorProduct.PushoutAction

/-!
# Base change of a differential operator along an affine chart of a fibre product

Let `a : X ⟶ S` and `b : Y ⟶ S` be morphisms of schemes, let `F`, `F'` be quasi-coherent
`𝒪_X`-modules, let `G` be a quasi-coherent `𝒪_Y`-module and let `D : F ⟶ F'` be a differential
operator of order at most `k` on `X/S`. On an affine chart
`Spec (A ⊗_R B) ⟶ X ×_S Y` of the fibre product, with `R = Γ(S, W)`, `A = Γ(X, U)`,
`B = Γ(Y, V)`, the sections of the box product `F ⊠ G` are the tensor product over `R` of the
sections of `F` on `Spec A` and of `G` on `Spec B`, and the differential operators of order at
most `k` on `X ×_S Y / Y` over the opens of the chart are the differential operators of order at
most `k` relative to `B ⟶ A ⊗_R B` on those sections. So the base change `D ⊗ id` of Tag 0G37
transports to a differential operator of order at most `k` on `X ×_S Y / Y` over the opens of the
chart, and it is the only one carrying the section corresponding to `s ⊗ t` to the one
corresponding to `D s ⊗ t`. This is a statement about one chart: the chart-wise operators are not
glued here.

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.boxSectionsEquiv`: the sections of `F ⊠ G` on a chart,
  identified `A ⊗_R B`-linearly with `Γ(Spec A, F) ⊗_R Γ(Spec B, G)`.
* `DCAG.FibreProductAffineChart.Chart.boxDiffOpTensorEquiv`: the two combined, so that a
  differential operator of order at most `k` on `X ×_S Y / Y` over the opens of a chart is a
  differential operator of order at most `k` relative to `B ⟶ A ⊗_R B` on
  `Γ(Spec A, F) ⊗_R Γ(Spec B, G)`.

## Implementation notes

The chart identification is taken in the inverse-image spelling, so that the modules of sections
are the ones `DCAG.FibreProductAffineChart.chartExternalTensorSectionsIso` describes; the
restriction spelling of `DCAG.FibreProductAffineChart.Chart.diffOpEquiv` would have to be
bridged by `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` at every use. Both are
built the same way: the comparison across the open immersion of the chart, then Tag 0G44 on the
affine chart, the relative base being shrunk from `Y` to the affine open `Spec B` by
`AlgebraicGeometry.isGlobalDiffOpOfOrder_comp_isOpenImmersion_iff`.

`DCAG.FibreProductAffineChart.Chart.boxSectionsEquiv` upgrades
`DCAG.FibreProductAffineChart.chartExternalTensorSectionsBaseIso` from `R`-linear to
`A ⊗_R B`-linear, which is what the order predicate needs: it is the same underlying map, with
`DCAG.TensorProductPushout.cancelBaseChangePushout` in place of the `R`-linear cancellation.
None of the scalar structures involved is a global Mathlib instance, and they are installed with
`attribute [local instance]`.

The scalar actions on the modules of sections are named `def`s rather than `letI`s inside each
statement, so that the same actions are in scope in a statement and in its proof.

## References

* [Stacks Project, Tag 0G37](https://stacks.math.columbia.edu/tag/0G37)
* [Stacks Project, Tag 0G44](https://stacks.math.columbia.edu/tag/0G44)
* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct TopologicalSpace
open CommRingCat

universe u

attribute [local instance] DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback

namespace DCAG.FibreProductAffineChart

open _root_.AlgebraicGeometry RingHomClass

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

/-! ### Differential operators on the first factor of a chart -/

section Left

variable [Algebra Γ(S, c.base) Γ(X, c.left)]
  (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
variable (F : X.Modules)

/-- The action of `Γ(X, U)` on the sections of the inverse image of an `𝒪_X`-module on the first
factor `Spec Γ(X, U)` of a chart. -/
@[instance_reducible]
noncomputable def leftModuleAlg :
    Module Γ(X, c.left) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  Module.compHom _ (Scheme.ΓSpecIso (.of Γ(X, c.left))).inv.hom

attribute [local instance] leftModuleAlg

/-- The action of `Γ(S, W)` on the sections of the inverse image of an `𝒪_X`-module on the first
factor `Spec Γ(X, U)` of a chart. -/
@[instance_reducible]
noncomputable def leftModuleBase :
    Module Γ(S, c.base) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  Module.compHom _ (algebraMap Γ(S, c.base) Γ(X, c.left))

attribute [local instance] leftModuleBase

/-- The action of `Γ(S, W)` on the sections over the first factor of a chart is the restriction of
the action of `Γ(X, U)`. -/
theorem leftTower :
    IsScalarTower Γ(S, c.base) Γ(X, c.left)
      Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] leftTower

variable (F' : X.Modules) [F.IsQuasicoherent] (k : ℕ)

include hl in
/-- The structure morphism of the first factor of a chart is `Spec` of the chart's first
structure map, followed by the open immersion of the chart's base. -/
theorem fromSpecLeft_comp_eq :
    c.fromSpecLeft ≫ a =
      Spec.map (ofHom (algebraMap Γ(S, c.base) Γ(X, c.left))) ≫ c.fromSpecBase := by
  rw [hl]; exact c.specMap_leftHom_fromSpec.symm

end Left

/-! ### Differential operators on the second factor of a chart -/

section Right

variable [Algebra Γ(S, c.base) Γ(Y, c.right)] (G : Y.Modules)

/-- The action of `Γ(Y, V)` on the sections of the inverse image of an `𝒪_Y`-module on the second
factor `Spec Γ(Y, V)` of a chart. -/
@[instance_reducible]
noncomputable def rightModuleAlg :
    Module Γ(Y, c.right) Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  Module.compHom _ (Scheme.ΓSpecIso (.of Γ(Y, c.right))).inv.hom

attribute [local instance] rightModuleAlg

/-- The action of `Γ(S, W)` on the sections of the inverse image of an `𝒪_Y`-module on the second
factor `Spec Γ(Y, V)` of a chart. -/
@[instance_reducible]
noncomputable def rightModuleBase :
    Module Γ(S, c.base) Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  Module.compHom _ (algebraMap Γ(S, c.base) Γ(Y, c.right))

attribute [local instance] rightModuleBase

/-- The action of `Γ(S, W)` on the sections over the second factor of a chart is the restriction
of the action of `Γ(Y, V)`. -/
theorem rightTower :
    IsScalarTower Γ(S, c.base) Γ(Y, c.right)
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] rightModuleAlg rightModuleBase rightTower

variable (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)

include hr in
/-- The structure morphism of the second factor of a chart is `Spec` of the chart's second
structure map, followed by the open immersion of the chart's base. -/
theorem fromSpecRight_comp_eq :
    c.fromSpecRight ≫ b =
      Spec.map (ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right))) ≫ c.fromSpecBase := by
  rw [hr]; exact c.specMap_rightHom_fromSpec.symm

end Right

/-! ### Differential operators on a chart, in the inverse-image spelling -/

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

/-- The affine chart attached to a chart of a fibre product, as
`DCAG.FibreProductAffineChart.affineChart` of the chart's three structure maps. -/
noncomputable abbrev chartAffine :
    Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))) ⟶ pullback a b :=
  affineChart a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
    c.fromSpecLeft c.fromSpecRight c.fromSpecBase
    (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm

/-- A chart, read through `DCAG.FibreProductAffineChart.Chart.specIso` as the spectrum of a
tensor product, is its affine chart. -/
theorem specIso_inv_ι_eq : (c.specIso hl hr).inv ≫ c.ι = c.chartAffine hl hr :=
  specIso_inv_ι c hl hr

/-- The action of `Γ(X, U) ⊗_{Γ(S, W)} Γ(Y, V)` on the sections over a chart of the inverse image
of a module on the fibre product. -/
@[instance_reducible]
noncomputable def boxModuleAlg (M : (pullback a b).Modules) :
    Module (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  Module.compHom _
    (Scheme.ΓSpecIso (.of (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right)))).inv.hom

attribute [local instance] boxModuleAlg

/-- The action of `Γ(Y, V)` on the sections over a chart of the inverse image of a module on the
fibre product. -/
@[instance_reducible]
noncomputable def boxModuleBase (M : (pullback a b).Modules) :
    Module Γ(Y, c.right)
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  Module.compHom _
    (algebraMap Γ(Y, c.right) (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right)))

attribute [local instance] boxModuleBase

/-- The action of `Γ(Y, V)` on the sections over a chart is the restriction of the action of
`Γ(X, U) ⊗_{Γ(S, W)} Γ(Y, V)`. -/
theorem boxTower (M : (pullback a b).Modules) :
    IsScalarTower Γ(Y, c.right) (Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
      Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤) :=
  IsScalarTower.of_compHom _ _ _

attribute [local instance] boxTower

/-! ### The sections of a box product on a chart, over the ring of the chart -/

variable (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The sections of `F ⊠ G` on a chart, identified with the tensor product over
`Γ(X, U) ⊗_{Γ(S, W)} Γ(Y, V)` of the two base-changed modules of sections. This is
`DCAG.FibreProductAffineChart.chartExternalTensorSectionsIso` read at the chart morphism in its
`DCAG.FibreProductAffineChart.Chart.specIso` form. -/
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
      ((Scheme.Modules.pullbackCongr (c.specIso_inv_ι_eq hl hr)).app
        (externalTensorProduct a b F G)) ≪≫
    chartExternalTensorSectionsIso a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
      c.fromSpecLeft c.fromSpecRight c.fromSpecBase
      (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm F G

/-- **The sections of a box product on a chart.** The module of sections of `F ⊠ G` on a chart is
the tensor product over `Γ(S, W)` of the sections of `F` on `Spec Γ(X, U)` and of `G` on
`Spec Γ(Y, V)`, linearly over `Γ(X, U) ⊗_{Γ(S, W)} Γ(Y, V)`, which acts on the tensor product by
`(f ⊗ g) • (s ⊗ t) = (f • s) ⊗ (g • t)`. -/
@[stacks 0G46 "the OBJECT half of the affine description of the remark: on an affine chart of \
`X ×_S Y`, and so in particular for `X = Spec A`, `Y = Spec B`, `S = Spec R` and the chart whose \
three opens are everything, the module of sections of `F ⊠ G` is `M ⊗_R N`, linearly over the \
ring `A ⊗_R B` of the chart. NOT the morphism half `(D, D') ↦ D ⊗ D'`, which is \
`Chart.boxHom_boxSectionOfTensor`"]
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

end Box

end Chart

end DCAG.FibreProductAffineChart

end
