/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Pasting

/-!
# Base change morphisms are local on the new base

Let `f ∘ g' = g ∘ f'` be a commutative square of schemes with `g : S' ⟶ S`, and `ℱ` a module on the
source of `f`.  If the base change morphism `g^* f_* ℱ ⟶ f'_* (g')^* ℱ` is an isomorphism for the
restrictions of the square to the members of an open cover of `S'`, then it is an isomorphism.

## Main results

* `isIso_baseChangeNatTrans_of_isOpenCover`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02KH
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeCohomology

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The restriction of a commutative square to an open of `S'` commutes. -/
theorem pasteBase_restrictSquare (w : g' ≫ f = f' ≫ g) (V : S'.Opens) :
    ((f' ⁻¹ᵁ V).ι ≫ g') ≫ f = (f' ∣_ V) ≫ (V.ι ≫ g) :=
  pasteBase w (AffineBaseChange.restrictSquare f' V)

/-- If the base change morphism of the restriction to an open `V` is an isomorphism at `ℱ`, then so
is the restriction to `V` of the base change morphism. -/
theorem isIso_pullback_map_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (V : S'.Opens)
    (M : X.Modules)
    (hw : IsIso ((AffinePushforward.baseChangeNatTrans (pasteBase_restrictSquare w V)).app M)) :
    IsIso ((Scheme.Modules.pullback V.ι).map
      ((AffinePushforward.baseChangeNatTrans w).app M)) := by
  have key := congrArg (fun t ↦ NatTrans.app t M)
    (baseChangeSquare_pasteBase w (AffineBaseChange.restrictSquare f' V))
  simp only [TwoSquare.whiskerRight_app, TwoSquare.whiskerLeft_app,
    natTrans_baseChangeSquare] at key
  rw [key] at hw
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hw
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f' V _) hw

/-- If the base change morphisms of the restrictions to the members of an open cover of `S'` are
isomorphisms at `ℱ`, then so is the base change morphism. -/
theorem isIso_baseChangeNatTrans_of_isOpenCover (w : g' ≫ f = f' ≫ g) (M : X.Modules)
    {I : Type*} (V : I → S'.Opens) (hV : IsOpenCover V)
    (hloc : ∀ i, IsIso ((AffinePushforward.baseChangeNatTrans
      (pasteBase_restrictSquare w (V i))).app M)) :
    IsIso ((AffinePushforward.baseChangeNatTrans w).app M) := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _ V hV fun i ↦ ?_
  have := isIso_pullback_map_baseChangeNatTrans w (V i) M (hloc i)
  have : IsIso ((Scheme.Modules.restrictFunctor (V i).ι).map
      ((AffinePushforward.baseChangeNatTrans w).app M) ≫
      (Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.app _) := by
    rw [(Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.app _)

end DCAG.AlgebraicGeometry.FlatBaseChangeCohomology
