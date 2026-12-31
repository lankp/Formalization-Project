/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/Anticommutation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.IteratedContraction
public import Preliminaries.SheavesOfModules.SheafifiedDifferential

/-!
# The Koszul differentials of two linear forms anticommute

## Main results

* `PresheafOfModules.exteriorKoszulD_comp_exteriorKoszulD_comm`: the Koszul differentials of two
  linear forms on a presheaf of modules anticommute.
* `PresheafOfModules.exteriorKoszulDOf_comp_exteriorKoszulDOf_comm`: the Koszul differentials of two
  linear forms on a presheaf of modules anticommute, for degrees `p = q + 1` and `q = r + 1`.
* `SheafOfModules.koszulD_comp_koszulD_comm`: the Koszul differentials of two linear forms on the
  exterior algebra of a sheaf of modules anticommute.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules DCAG DCAG.GradedAlgebra

open scoped ExteriorAlgebra

/-! ## The sectionwise exterior algebra of a presheaf of modules -/

namespace PresheafOfModules

universe v u w a

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The Koszul differentials of two linear forms on a presheaf of modules anticommute. -/
theorem exteriorKoszulD_comp_exteriorKoszulD_comm
    (φ ψ : ExteriorFunctional.{v, u, w, a} F) (n : ℤ) :
    exteriorKoszulD F ψ (n + 1) ≫ exteriorKoszulD F φ n =
      -(exteriorKoszulD F φ (n + 1) ≫ exteriorKoszulD F ψ n) := by
  refine hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine exteriorAlgebraPieceVal_injective n F X ?_
  change Koszul.contraction (φ.dual X) (Koszul.contraction (ψ.dual X)
      (exteriorAlgebraPieceVal (n + 1 + 1) F X x)) = _
  exact Koszul.contraction_contraction_comm _ _ _

variable {F}

/-- The Koszul differentials of two linear forms on a presheaf of modules anticommute, for degrees
`p = q + 1` and `q = r + 1`. -/
theorem exteriorKoszulDOf_comp_exteriorKoszulDOf_comm
    (φ ψ : ExteriorFunctional.{v, u, w, a} F) {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    exteriorKoszulDOf ψ h ≫ exteriorKoszulDOf φ h' =
      -(exteriorKoszulDOf φ h ≫ exteriorKoszulDOf ψ h') := by
  subst h'
  subst h
  exact exteriorKoszulD_comp_exteriorKoszulD_comm F φ ψ r

end PresheafOfModules

/-! ## The exterior algebra of a sheaf of modules -/

namespace SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))
  (φ ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)

/-- The Koszul differentials of two linear forms on the exterior algebra of a sheaf of modules
anticommute. -/
theorem koszulD_comp_koszulD_comm {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    koszulD J F ψ h ≫ koszulD J F φ h' = -(koszulD J F φ h ≫ koszulD J F ψ h') := by
  refine sheafification_hom_ext_apply (𝟙 (toRingCat J Osharp).obj) fun X s ↦ ?_
  have key : ∀ a b : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val,
      (koszulD J F a h').val.app X ((koszulD J F b h).val.app X (exteriorUnit J F p X s)) =
        exteriorUnit J F r X (Hom.app (PresheafOfModules.exteriorKoszulDOf b h ≫
          PresheafOfModules.exteriorKoszulDOf a h') X s) := fun a b ↦ by
    rw [koszulD_exteriorUnit, koszulD_exteriorUnit, ← PresheafOfModules.comp_app_apply]
  change (koszulD J F φ h').val.app X ((koszulD J F ψ h).val.app X (exteriorUnit J F p X s)) =
    -((koszulD J F ψ h').val.app X ((koszulD J F φ h).val.app X (exteriorUnit J F p X s)))
  rw [key, key, PresheafOfModules.exteriorKoszulDOf_comp_exteriorKoszulDOf_comm φ ψ h h',
    show Hom.app (-(PresheafOfModules.exteriorKoszulDOf φ h ≫
          PresheafOfModules.exteriorKoszulDOf ψ h')) X s =
        -(Hom.app (PresheafOfModules.exteriorKoszulDOf φ h ≫
          PresheafOfModules.exteriorKoszulDOf ψ h') X s) from rfl]
  exact map_neg _ _

end SheafOfModules

end
