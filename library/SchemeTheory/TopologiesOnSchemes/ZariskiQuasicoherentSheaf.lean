/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ZariskiQuasicoherentSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# Restriction and pullback along open immersions

## Main results

* `DCAG.Sites.restrictFunctorIsoPullback_comp`: Mathlib's isomorphism between the restriction and
  the pullback of modules along an open immersion is compatible with composition.
* `DCAG.Sites.restrictFunctorIsoPullback_congr`: it is compatible with equalities of morphisms.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Scheme.Modules

universe u

namespace DCAG.Sites

variable {W W' X Y Z : Scheme.{u}}

/-- A composite of restriction maps from an open to itself is the identity. -/
private theorem presheaf_map_comp₄_self (M : X.Modules) {A B C D : (X.Opens)ᵒᵖ}
    (h₁ : A ⟶ B) (h₂ : B ⟶ C) (h₃ : C ⟶ D) (h₄ : D ⟶ A) :
    M.presheaf.map h₁ ≫ M.presheaf.map h₂ ≫ M.presheaf.map h₃ ≫ M.presheaf.map h₄ = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    Subsingleton.elim (h₁ ≫ h₂ ≫ h₃ ≫ h₄) (𝟙 A)]
  exact M.presheaf.map_id A

/-- Under conjugation, `restrictFunctorComp` is `pushforwardComp`. -/
theorem conjugateEquiv_restrictFunctorComp_hom (l : W' ⟶ W) (j : W ⟶ Z) [IsOpenImmersion l]
    [IsOpenImmersion j] :
    conjugateEquiv ((restrictAdjunction j).comp (restrictAdjunction l))
      (restrictAdjunction (l ≫ j)) (restrictFunctorComp l j).hom = (pushforwardComp l j).hom := by
  refine NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
  rw [conjugateEquiv_apply_app]
  simp only [Hom.comp_app, Adjunction.comp_counit_app, pushforward_map_app,
    restrictAdjunction_unit_app_app, restrictFunctorComp_hom_app_app,
    restrictAdjunction_counit_app_app, pushforwardComp_hom_app_app]
  exact presheaf_map_comp₄_self M _ _ _ _

/-- The isomorphism between restriction and pullback along open immersions is compatible with
composition. -/
theorem restrictFunctorIsoPullback_comp (l : W' ⟶ W) (j : W ⟶ Z) [IsOpenImmersion l]
    [IsOpenImmersion j] (M : Z.Modules) :
    (restrictFunctorComp l j).hom.app M ≫
        ((restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M) ≫
          (restrictFunctorIsoPullback l).hom.app ((pullback j).obj M) ≫
          (pullbackComp l j).hom.app M) =
      (restrictFunctorIsoPullback (l ≫ j)).hom.app M := by
  have h : (restrictFunctorComp l j).hom ≫
      Functor.whiskerRight (restrictFunctorIsoPullback j).hom (restrictFunctor l) ≫
        Functor.whiskerLeft (pullback j) (restrictFunctorIsoPullback l).hom =
      (restrictFunctorIsoPullback (l ≫ j)).hom ≫ (pullbackComp l j).inv := by
    refine (conjugateEquiv ((pullbackPushforwardAdjunction j).comp
      (pullbackPushforwardAdjunction l)) (restrictAdjunction (l ≫ j))).injective ?_
    rw [← conjugateEquiv_comp _ (pullbackPushforwardAdjunction (l ≫ j)) _,
      ← conjugateEquiv_comp _ ((restrictAdjunction j).comp (restrictAdjunction l)) _,
      ← conjugateEquiv_comp _ ((pullbackPushforwardAdjunction j).comp (restrictAdjunction l)) _,
      conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
      conjugateEquiv_restrictFunctorComp_hom, conjugateEquiv_pullbackComp_inv]
    simp [restrictFunctorIsoPullback, CategoryTheory.conjugateEquiv_leftAdjointUniq_hom]
  have h' := congrArg (· ≫ (pullbackComp l j).hom.app M) (NatTrans.congr_app h M)
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using h'

/-- The isomorphism between restriction and pullback along an open immersion is compatible with
equalities of morphisms. -/
theorem restrictFunctorIsoPullback_congr {f g : Y ⟶ X} (hf : f = g) [IsOpenImmersion f]
    [IsOpenImmersion g] :
    (restrictFunctorCongr hf).hom ≫ (restrictFunctorIsoPullback g).hom =
      (restrictFunctorIsoPullback f).hom ≫ (pullbackCongr hf).hom := by
  subst hf
  have h : restrictFunctorCongr (rfl : f = f) = Iso.refl _ :=
    Iso.ext (NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun V ↦
      (restrictFunctorCongr_hom_app_app rfl M).trans (M.presheaf.map_id _)))
  simp [h, pullbackCongr]

/-- `pullbackCongr rfl` is the identity. -/
@[simp]
theorem pullbackCongr_rfl_hom_app (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl

/-- The inverse of `pullbackCongr rfl` is the identity. -/
@[simp]
theorem pullbackCongr_rfl_inv_app (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackCongr (rfl : f = f)).inv.app M = 𝟙 _ := rfl

end DCAG.Sites

end
