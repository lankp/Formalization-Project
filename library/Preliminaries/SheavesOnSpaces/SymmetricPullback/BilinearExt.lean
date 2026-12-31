/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/BilinearExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra

/-!
# Bilinear maps on pullbacks of sheaves of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and `M`, `N` sheaves of `𝒪_Y`-modules.

## Main results

* `DCAG.RingedSpace.pullbackBilinear_ext`: two bilinear maps `f^*M × f^*N ⟶ Q` are equal if they
  agree on the pullbacks of local sections of `M` and `N`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

section BilinearExt

variable {M N : SheafOfModules.{u} (structureRingSheaf Y)}
  {Q : SheafOfModules.{u} (structureRingSheaf X)}
  (β γ : SheafOfModules.BilinearMap ((pullbackFunctor f).obj M)
    ((pullbackFunctor f).obj N) Q)

/-- If two bilinear maps `f^*M × f^*N ⟶ Q` agree on the pullbacks of sections over a common open
subset, then the maps on the stalks at `p` agree on the germs of the pullbacks of `a ∈ M(V)` and
`b ∈ N(W)`. -/
private lemma stalkMul_eq_of_pullbackUnit
    (h : ∀ (V : Opens Y.carrier) (a : M.val.obj (op V)) (b : N.val.obj (op V)),
      β.app (op ((opensMap f).obj V)) (pullbackUnit f M (op V) a)
          (pullbackUnit f N (op V) b) =
        γ.app (op ((opensMap f).obj V)) (pullbackUnit f M (op V) a)
          (pullbackUnit f N (op V) b))
    (p : X.carrier) (V : Opens Y.carrier) (hxV : f.hom.base p ∈ V) (a : M.val.obj (op V))
    (W : Opens Y.carrier) (hxW : f.hom.base p ∈ W) (b : N.val.obj (op W)) :
    stalkMul β p
        (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hxV
          (pullbackUnit f M (op V) a))
        (grpGerm X ((pullbackFunctor f).obj N).val p ((opensMap f).obj W) hxW
          (pullbackUnit f N (op W) b)) =
      stalkMul γ p
        (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hxV
          (pullbackUnit f M (op V) a))
        (grpGerm X ((pullbackFunctor f).obj N).val p ((opensMap f).obj W) hxW
          (pullbackUnit f N (op W) b)) := by
  have hxVW : f.hom.base p ∈ V ⊓ W := ⟨hxV, hxW⟩
  rw [← grpGerm_pullbackUnit_restrict f M p (inf_le_left : V ⊓ W ≤ V) hxVW a,
    ← grpGerm_pullbackUnit_restrict f N p (inf_le_right : V ⊓ W ≤ W) hxVW b,
    stalkMul_grpGerm β p ((opensMap f).obj (V ⊓ W)) hxVW _ _,
    stalkMul_grpGerm γ p ((opensMap f).obj (V ⊓ W)) hxVW _ _]
  exact congrArg _ (h (V ⊓ W) _ _)

/-- Two bilinear maps `f^*M × f^*N ⟶ Q` are equal if they agree on the pullbacks of `a ∈ M(V)` and
`b ∈ N(V)` for all open subsets `V` of `Y`. -/
theorem pullbackBilinear_ext
    (h : ∀ (V : Opens Y.carrier) (a : M.val.obj (op V)) (b : N.val.obj (op V)),
      β.app (op ((opensMap f).obj V)) (pullbackUnit f M (op V) a)
          (pullbackUnit f N (op V) b) =
        γ.app (op ((opensMap f).obj V)) (pullbackUnit f M (op V) a)
          (pullbackUnit f N (op V) b))
    (U : Opens X.carrier) (x : ((pullbackFunctor f).obj M).val.obj (op U))
    (y : ((pullbackFunctor f).obj N).val.obj (op U)) :
    β.app (op U) x y = γ.app (op U) x y := by
  refine section_ext_grpGerm Q U _ _ fun p hp ↦ ?_
  rw [← stalkMul_grpGerm β p U hp x y, ← stalkMul_grpGerm γ p U hp x y]
  have hy : ∀ (V : Opens Y.carrier) (hxV : f.hom.base p ∈ V) (a : M.val.obj (op V))
      (gy : grpStalk X ((pullbackFunctor f).obj N).val p),
      stalkMul β p
          (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hxV
            (pullbackUnit f M (op V) a)) gy =
        stalkMul γ p
          (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hxV
            (pullbackUnit f M (op V) a)) gy := by
    intro V hxV a gy
    exact LinearMap.congr_fun
      (pullbackStalk_linearMap_ext f N p
        (stalkMulLeft β p (grpGerm X ((pullbackFunctor f).obj M).val p
          ((opensMap f).obj V) hxV (pullbackUnit f M (op V) a)))
        (stalkMulLeft γ p (grpGerm X ((pullbackFunctor f).obj M).val p
          ((opensMap f).obj V) hxV (pullbackUnit f M (op V) a)))
        (fun W hxW b ↦ stalkMul_eq_of_pullbackUnit f β γ h p V hxV a W hxW b)) gy
  exact LinearMap.congr_fun
    (pullbackStalk_linearMap_ext f M p
      (stalkMulRight β p (grpGerm X ((pullbackFunctor f).obj N).val p U hp y))
      (stalkMulRight γ p (grpGerm X ((pullbackFunctor f).obj N).val p U hp y))
      (fun V hxV a ↦ hy V hxV a _))
    (grpGerm X ((pullbackFunctor f).obj M).val p U hp x)

end BilinearExt

end DCAG.RingedSpace
