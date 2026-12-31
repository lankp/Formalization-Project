/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorStalkUngraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf

/-!
# Stalks of the exterior powers

## Main definitions

* `SheafOfModules.exteriorPowerStalkEquiv`: the stalk of the exterior power of `M` is the exterior
  power of the stalk.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPowerStalkEquiv`: the stalk of the
  exterior power of `M` is the exterior power of the stalk.

## Main results

* `SheafOfModules.isIso_stalkFunctor_map_extPowCmp`: the morphism from the presheaf of exterior
  powers to the exterior power is an isomorphism on stalks.
* `SheafOfModules.exteriorPowerStalkEquiv_germ_homogeneousProd`: the isomorphism of stalks sends the
  germ of a product of sections to the product of their germs.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Sheaf
open DirectSum

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (A : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
  (gen : M ⟶ A.piece 1) (hA : GradedAlgebra.IsExteriorAlgebra A gen)

/-! ### The stalk of an exterior power of a sheaf of modules -/

/-- The morphism from the presheaf of exterior powers to the exterior power is an isomorphism on
stalks. -/
theorem isIso_stalkFunctor_map_extPowCmp (n : ℕ) (x : ↥X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
          gen hA.1 n))) := by
  have key : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf _).map
          (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
            gen hA.1 n)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf _).map
            (PresheafOfModules.sheafifyUnit
              (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))
              (PresheafOfModules.extPow.{u, u, u, u} n M.val))) ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf _).map
            ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map
              (exteriorPieceIso M A gen hA (n : ℤ)).hom)) := by
    refine Eq.trans (congrArg
      (fun f ↦ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf _).map f))
      (extPowCmp_eq_sheafifyUnit_comp M A gen hA.1 hA n)) ?_
    exact Eq.trans (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map_comp _ _))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _)
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map
          (exteriorPieceIso M A gen hA (n : ℤ)).hom))) := inferInstance
  rw [key]
  exact IsIso.comp_isIso'
    (isIso_stalkFunctor_map_sheafifyUnit (PresheafOfModules.extPow.{u, u, u, u} n M.val) x) h2

/-- The stalk of the exterior power of `M` is the exterior power of the stalk. -/
@[ega "0 4.1.5"]
noncomputable def exteriorPowerStalkEquiv (n : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (A.piece (n : ℤ)).val.presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^n ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  PresheafOfModules.extPowStalkEquivOfStalkIso M.val x n
    (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property) gen hA.1 n)
    (isIso_stalkFunctor_map_extPowCmp A gen hA n x)

/-- The isomorphism of stalks sends the germ of a product of sections to the product of their germs.
-/
theorem exteriorPowerStalkEquiv_germ_homogeneousProd (n : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (s : Fin n → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA n x
        (TopCat.Presheaf.germ (A.piece (n : ℤ)).val.presheaf U x hx
          (A.toPresheafGradedAlgebra.homogeneousProd (op U) n
            fun i ↦ gen.val.app (op U) (s i))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
        fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (s i) := by
  have hcmp : PresheafOfModules.Hom.app
        (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
          gen hA.1 n) (op U)
        (exteriorPower.ιMulti
          ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) n s) =
      A.toPresheafGradedAlgebra.homogeneousProd (op U) n
        fun i ↦ gen.val.app (op U) (s i) :=
    DCAG.GradedAlgebra.extCmpSections_ιMulti A.toPresheafGradedAlgebra gen.val
      (fun Y y ↦ hA.1 Y y) n (op U) s
  refine Eq.trans (congrArg (fun z ↦ exteriorPowerStalkEquiv A gen hA n x
    (TopCat.Presheaf.germ (A.piece (n : ℤ)).val.presheaf U x hx z)) hcmp.symm) ?_
  exact PresheafOfModules.extPowStalkEquivOfStalkIso_germ_ιMulti M.val x n _ _ U hx s

end SheafOfModules

/-! ### The comparison for a package of the three algebras, and on a ringed space -/

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {G : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

/-- **The stalk of an exterior power** ([Stacks, Tag 01CH]). For tensor, exterior and symmetric
algebras of `G` given by `TensorExteriorSymmetricAlgebras`, the stalk of the degree-`n` exterior
power `⋀ⁿ G` is `⋀ⁿ` of the stalk of `G`. -/
noncomputable def exteriorPowerStalkEquiv
    (A : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X) G) (n : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (A.exteriorPower n).val.presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^n ↑(TopCat.Presheaf.stalk G.val.presheaf x) :=
  SheafOfModules.exteriorPowerStalkEquiv A.exterior A.exteriorGenerator
    A.exterior_isExteriorAlgebra n x

end SheafOfModules.TensorExteriorSymmetricAlgebras

end
