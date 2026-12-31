/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Pasting

/-!
# The base change morphism and open coverings of the base

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_cover`: the base change
  morphism of a square is an isomorphism on a module if it is one over every member of an open
  covering of the base `S'`.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- If the base change morphism of the restriction of a square to an open `V` of `S'` is an
isomorphism on `F`, so is the inverse image to `V` of the base change morphism of the square. -/
theorem isIso_pullback_map_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (F : X.Modules)
    (V : S'.Opens)
    (H : IsIso ((AffinePushforward.baseChangeNatTrans
      (comp_square w (AffineBaseChange.restrictSquare f' V))).app F)) :
    IsIso ((Scheme.Modules.pullback V.ι).map
      ((AffinePushforward.baseChangeNatTrans w).app F)) := by
  rw [baseChangeNatTrans_comp_square_app w (AffineBaseChange.restrictSquare f' V)] at H
  have hC : IsIso ((AffinePushforward.baseChangeNatTrans
      (AffineBaseChange.restrictSquare f' V)).app ((Scheme.Modules.pullback g').obj F)) :=
    AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f' V _
  have hD : IsIso ((Scheme.Modules.pushforward (f' ∣_ V)).map
      ((Scheme.Modules.pullbackComp (f' ⁻¹ᵁ V).ι g').hom.app F)) :=
    Functor.map_isIso _ _
  have hA : IsIso ((Scheme.Modules.pullbackComp V.ι g).inv.app
      ((Scheme.Modules.pushforward f).obj F)) := inferInstance
  have hCD := @IsIso.comp_isIso _ _ _ _ _ _ _ hC hD
  have h₁ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hA H
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hCD h₁

/-- If the base change morphism of the restriction of a square to every member of an open covering
of `S'` is an isomorphism on `F`, so is the base change morphism of the square. -/
theorem isIso_baseChangeNatTrans_of_cover (w : g' ≫ f = f' ≫ g) (F : X.Modules)
    {I : Type*} (V : I → S'.Opens) (hV : IsOpenCover V)
    (H : ∀ i, IsIso ((AffinePushforward.baseChangeNatTrans
      (comp_square w (AffineBaseChange.restrictSquare f' (V i)))).app F)) :
    IsIso ((AffinePushforward.baseChangeNatTrans w).app F) := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _ V hV fun i ↦ ?_
  have hp := isIso_pullback_map_baseChangeNatTrans w F (V i) (H i)
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.naturality
    ((AffinePushforward.baseChangeNatTrans w).app F)
  have he : IsIso ((Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.app
      ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pullback g).obj F)) := inferInstance
  have h₂ : IsIso ((Scheme.Modules.restrictFunctor (V i).ι).map
      ((AffinePushforward.baseChangeNatTrans w).app F) ≫
      (Scheme.Modules.restrictFunctorIsoPullback (V i).ι).hom.app _) := by
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ he hp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h₂

end DCAG.AlgebraicGeometry.AffineBaseChangeIso

end
