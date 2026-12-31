/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finite presentation of a factor

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_of_comp`: if `f ≫ g` is locally of finite
  presentation and `g` is locally of finite type, `f` is locally of finite presentation.
* `AlgebraicGeometry.finitePresentation_of_comp`: if `f ≫ g` is of finite presentation and `g` is
  quasi-separated and locally of finite type, `f` is of finite presentation.

## References

* [Stacks Project, Tag 02FV](https://stacks.math.columbia.edu/tag/02FV)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- Let `P` and `P'` be properties of morphisms given by properties `Q` and `Q'` of ring maps. If `Q
(b ∘ a)` and `Q' a` imply `Q b`, then `P (f ≫ g)` and `P' g` imply `P f`. -/
private theorem HasRingHomProperty.of_comp_of
    {P P' : MorphismProperty Scheme.{u}}
    {Q Q' : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    [HasRingHomProperty P Q] [HasRingHomProperty P' Q']
    (H : ∀ {R T A : Type u} [CommRing R] [CommRing T] [CommRing A],
      ∀ (a : R →+* T) (b : T →+* A), Q (b.comp a) → Q' a → Q b)
    {X Y S : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ S} (h : P (f ≫ g)) (hg : P' g) : P f := by
  wlog hS : IsAffine S generalizing X Y S
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))]
    intro U
    have hcomp := IsZariskiLocalAtTarget.restrict h U.1; rw [morphismRestrict_comp] at hcomp
    exact this hcomp (IsZariskiLocalAtTarget.restrict hg U.1) inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top Y)]
    intro U
    exact this (by simpa only [morphismRestrict_ι_assoc] using
      HasRingHomProperty.comp_of_isOpenImmersion P (f ⁻¹ᵁ U.1).ι (f ≫ g) h)
      (HasRingHomProperty.comp_of_isOpenImmersion (Q := Q') P' U.1.ι g hg) inferInstance
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
    intro U
    exact this (by simpa only [Category.assoc] using
      HasRingHomProperty.comp_of_isOpenImmersion P U.1.ι (f ≫ g) h) inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := P)] at h ⊢
  rw [HasRingHomProperty.iff_of_isAffine (P := P')] at hg
  exact H _ _ h hg

/-- **Stacks 02FV, (1).** If `f ≫ g` is locally of finite presentation and `g` is locally of finite
type, `f` is locally of finite presentation. -/
@[stacks 02FV "part (1)"]
theorem locallyOfFinitePresentation_of_comp {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [LocallyOfFinitePresentation (f ≫ g)]
    [LocallyOfFiniteType g] : LocallyOfFinitePresentation f :=
  HasRingHomProperty.of_comp_of
    (P := @LocallyOfFinitePresentation) (P' := @LocallyOfFiniteType)
    (fun a _ h ha ↦ RingHom.FinitePresentation.of_comp_finiteType a h ha)
    (f := f) (g := g) inferInstance inferInstance

/-- **Stacks 02FV, (2).** If `f ≫ g` is of finite presentation and `g` is quasi-separated and
locally of finite type, `f` is of finite presentation. -/
@[stacks 02FV "part (2)"]
theorem finitePresentation_of_comp {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hX : AlgebraicGeometry.FinitePresentation (f ≫ g))
    [QuasiSeparated g] [LocallyOfFiniteType g] :
    AlgebraicGeometry.FinitePresentation f := by
  have := hX.1; have := hX.2.1; have := hX.2.2
  exact ⟨locallyOfFinitePresentation_of_comp f g, QuasiCompact.of_comp f g,
    QuasiSeparated.of_comp f g⟩

end AlgebraicGeometry
