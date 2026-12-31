/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# Base change of direct images to an open of the target

For a morphism of schemes `f : X ⟶ S` and an open `V` of `S`:

* `DCAG.AlgebraicGeometry.AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare`: the base change
  morphism for the restriction of `f` to `V` is an isomorphism on every module.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChange

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- The inclusion of `f ⁻¹ᵁ V` followed by `f` is `f ∣_ V` followed by the inclusion of `V`. -/
lemma restrictSquare : (f ⁻¹ᵁ V).ι ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm

/-- The base change morphism for the restriction of `f` to `V`, formed with the restriction
adjunctions in place of the inverse images. -/
noncomputable def restrictMate :
    TwoSquare (Scheme.Modules.pushforward f) (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι)
      (Scheme.Modules.restrictFunctor V.ι) (Scheme.Modules.pushforward (f ∣_ V)) :=
  (mateEquiv (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)
      (Scheme.Modules.restrictAdjunction V.ι)).symm
    (AffinePushforward.pushforwardSquareIso (restrictSquare f V)).hom

/-- The base change morphism for the restriction of `f` to `V` is `restrictMate`, composed with the
comparisons of restrictions and inverse images. -/
lemma baseChangeNatTrans_restrictSquare :
    AffinePushforward.baseChangeNatTrans (restrictSquare f V) =
      TwoSquare.whiskerLeft (TwoSquare.whiskerRight (restrictMate f V)
          (Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction V.ι)
            (Scheme.Modules.restrictAdjunction V.ι)).hom)
        (Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)
          (Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ V).ι)).hom := by
  have e1 := DCAG.CategoryTheory.mateEquiv_symm_congr_left
    (Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ V).ι)
    (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)
    (Scheme.Modules.pullbackPushforwardAdjunction V.ι)
    (TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso (restrictSquare f V)).hom)
  have e2 := DCAG.CategoryTheory.mateEquiv_symm_congr_right
    (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)
    (Scheme.Modules.restrictAdjunction V.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction V.ι)
    (TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso (restrictSquare f V)).hom)
  rw [e2] at e1
  exact e1

/-- The value of `restrictMate` on a module, as a composite of three morphisms. -/
lemma restrictMate_app (M : X.Modules) :
    (restrictMate f V).app M =
      (Scheme.Modules.restrictFunctor V.ι).map ((Scheme.Modules.pushforward f).map
          ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M)) ≫
        (Scheme.Modules.restrictFunctor V.ι).map
          ((AffinePushforward.pushforwardSquareIso (restrictSquare f V)).hom.app
            ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj M)) ≫
        (Scheme.Modules.restrictAdjunction V.ι).counit.app
          ((Scheme.Modules.pushforward (f ∣_ V)).obj
            ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj M)) := by
  simp [restrictMate, mateEquiv]

/-- Applying `f_*` and restricting to `V` makes the unit of the restriction adjunction at `f ⁻¹ᵁ V`
invertible. -/
theorem isIso_unit_restrictPushforward (M : X.Modules) :
    IsIso ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M)) := by
  have ht := (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).left_triangle_components M
  have h0 : IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M) ≫
      (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).counit.app
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj M)) := by
    rw [ht]
    infer_instance
  have h1 : IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M)) :=
    IsIso.of_isIso_comp_right _
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).counit.app
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj M))
  have h2 : IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⋙
      Scheme.Modules.pushforward (f ∣_ V)).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M)) :=
    Functor.map_isIso (Scheme.Modules.pushforward (f ∣_ V)) _
  have hnat := (AffinePushforward.restrictPushforwardIso f V).hom.naturality
    ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M)
  have h3 : IsIso ((Scheme.Modules.pushforward f ⋙
      Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M) ≫
      (AffinePushforward.restrictPushforwardIso f V).hom.app _) := by
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h2
  exact IsIso.of_isIso_comp_right _ ((AffinePushforward.restrictPushforwardIso f V).hom.app _)

/-- The morphism `restrictMate` is invertible on every module. -/
theorem isIso_restrictMate_app (M : X.Modules) :
    IsIso ((restrictMate f V).app M) := by
  rw [restrictMate_app]
  have : IsIso ((Scheme.Modules.restrictFunctor V.ι).map ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app M))) :=
    isIso_unit_restrictPushforward f V M
  infer_instance

/-- The base change morphism for the restriction of `f` to `V` on a module, as a composite of three
morphisms. -/
lemma baseChangeNatTrans_restrictSquare_app (M : X.Modules) :
    (AffinePushforward.baseChangeNatTrans (restrictSquare f V)).app M =
      (Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction V.ι)
          (Scheme.Modules.restrictAdjunction V.ι)).hom.app
          ((Scheme.Modules.pushforward f).obj M) ≫
        (restrictMate f V).app M ≫
        (Scheme.Modules.pushforward (f ∣_ V)).map
          ((Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι)
            (Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ V).ι)).hom.app M) := by
  rw [show (AffinePushforward.baseChangeNatTrans (restrictSquare f V)) = _ from
    baseChangeNatTrans_restrictSquare f V]
  simp [TwoSquare.whiskerLeft, TwoSquare.whiskerRight]

/-- The base change morphism for the restriction of `f` to an open of the target is an isomorphism
on every module. -/
theorem isIso_baseChangeNatTrans_restrictSquare (M : X.Modules) :
    IsIso ((AffinePushforward.baseChangeNatTrans (restrictSquare f V)).app M) := by
  rw [baseChangeNatTrans_restrictSquare_app]
  have := isIso_restrictMate_app f V M
  infer_instance

end DCAG.AlgebraicGeometry.AffineBaseChange

end
