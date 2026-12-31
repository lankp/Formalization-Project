/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformSchemeFlattening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Transform.Flat
public import SchemeTheory.MoreOnFlatness.Blowup.Separation
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward

/-!
# Flatness of the strict transform of a scheme

## Main results

* `AlgebraicGeometry.flat_strictTransformToBlowUp_iff`: the strict transform of a scheme `X` over
  `S` is flat over the blowup if and only if the strict transform of the module `𝒪_X` is.

## References

* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (I : S.IdealSheafData)

/-- The module `𝒪_X` is flat over `Y` if and only if `X` is. -/
private theorem isFlatOver_unitModule_iff_flat {X Y : Scheme.{u}} (g : X ⟶ Y) :
    IsFlatOver g.toLRSHom.toShHom X.unitModule ↔ Flat g :=
  (forall_congr' fun z ↦ isFlatOverAt_unit_iff_isFlatAt g z).trans (Flat.iff_flat_stalkMap g).symm

/-- The module `𝒪_X` is flat over `X`. -/
private theorem isFlatOverAt_unitModule_id (x : X) :
    IsFlatOverAt (Scheme.Hom.toLRSHom (𝟙 X : X ⟶ X)).toShHom X.unitModule x :=
  (isFlatOver_unitModule_iff_flat (𝟙 X)).mpr inferInstance x

/-- The strict transform of `𝒪_X` with respect to the blowup of `X` is the structure sheaf of the
base change. -/
def strictTransformSheafComapUnitIso :
    DCAG.StrictTransform.sheaf (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f))
        (exceptionalIdeal (I.comap f)) X.unitModule ≅
      (DCAG.StrictTransform.baseChange (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f))).unitModule :=
  haveI : IsIso (DCAG.StrictTransform.π (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f))
      (exceptionalIdeal (I.comap f)) X.unitModule) := by
    exact isIso_strictTransformSheaf_quotient_of_flat_at_exceptional (𝟙 X : X ⟶ X) (I.comap f)
      X.unitModule fun x _ ↦ isFlatOverAt_unitModule_id x
  (asIso (DCAG.StrictTransform.π (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f))
      (exceptionalIdeal (I.comap f)) X.unitModule)).symm ≪≫
    Scheme.Modules.pullbackUnitIso (pullback.fst (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f)))

/-- The closed immersion of the blowup of `X` in the base change is compatible with the projections
to the blowup of `S`. -/
theorem strictTransformBlowUpι_comp_snd :
    strictTransformBlowUpι f I ≫ pullback.snd f (blowUpToBase I) =
      (strictTransformBlowUpComapIso f I).hom ≫ strictTransformToBlowUp f I :=
  Category.assoc _ _ _

/-- The strict transform of `X` is flat over the blowup of `S` if and only if the strict transform
of `𝒪_X` is. -/
theorem flat_strictTransformToBlowUp_iff :
    Flat (strictTransformToBlowUp f I) ↔
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) X.unitModule) := by
  let G := DCAG.StrictTransform.sheaf (𝟙 X : X ⟶ X) (blowUpToBase (I.comap f))
    (exceptionalIdeal (I.comap f)) X.unitModule
  have h₁ := isFlatOver_iff_of_moduleIso (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
    (strictTransformSheafBlowUpIso f I X.unitModule)
  have h₂ := isFlatOver_pushforward_iff (strictTransformBlowUpι f I)
    (pullback.snd f (blowUpToBase I)) G
  have h₃ := isFlatOver_iff_of_moduleIso
    (strictTransformBlowUpι f I ≫ pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
    (strictTransformSheafComapUnitIso f I)
  have h₄ := isFlatOver_unitModule_iff_flat
    (strictTransformBlowUpι f I ≫ pullback.snd f (blowUpToBase I))
  have : MorphismProperty.RespectsIso @Flat :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [strictTransformBlowUpι_comp_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @Flat)] at h₄
  exact h₄.symm.trans (h₃.symm.trans (h₂.trans h₁.symm))

end AlgebraicGeometry
