/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PullbackExactFromExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact

/-!
# Exactness of the pullback from left exactness of the extension of scalars

The pullback of sheaves of modules along a morphism `f` of ringed topoi is the inverse image
followed by the extension of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X`. It is exact if this extension of scalars
is left exact.

## Main results

* `DCAG.Sheaves.RingedToposModules.exactFunctor_pullbackModules_of_preservesFiniteLimits`: the
  pullback is exact if the extension of scalars preserves finite limits.

## References

* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe v u v' u' w

namespace DCAG.Sheaves.RingedToposModules

open AlgebraicGeometry

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The pullback of sheaves of modules along a morphism of ringed topoi is exact if the extension of
scalars along the inverse-image form `f⁻¹𝒪_Y ⟶ 𝒪_X` of its structure map preserves finite limits.
This holds if the map is flat, that is, for a flat morphism ([Stacks, Tag 04JC]). -/
public theorem exactFunctor_pullbackModules_of_preservesFiniteLimits
    (f : AlgebraicGeometry.RingedToposHom X Y)
    (hf : PreservesFiniteLimits
      (extendScalars.{w, v, u} X.J f.fSharpInverseImage.hom
        (DCAG.SheafOfModules.Tensor.ringSheaf
          ((inverseImageCommRingFunctor f.toToposHom).obj Y.O)).property
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)) :
    exactFunctor (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (f.toRingedToposModulesHom.pullbackModules) := by
  let := (pullbackAdjPushforwardModules f.toRingedToposModulesHom).isLeftAdjoint
  rw [exactFunctor_iff]
  refine ⟨?_, inferInstance⟩
  have h : PreservesFiniteLimits
      (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⋙
        extendScalars.{w, v, u} X.J f.fSharpInverseImage.hom
          (DCAG.SheafOfModules.Tensor.ringSheaf
            ((inverseImageCommRingFunctor f.toToposHom).obj Y.O)).property
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) :=
    preservesFiniteLimits_comp_of _ _
      (inverseImageModules_preservesFiniteLimits f.toToposHom
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) hf
  exact h

end DCAG.Sheaves.RingedToposModules

end
