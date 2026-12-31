/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleStructureSheafInverseImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint

/-!
# The pullback of modules along an étale morphism is the inverse image

## Main definitions

* `AlgebraicGeometry.Space.extendScalarsFSharpAdjunction`: the extension of scalars along `f⁻¹𝒪_Y ⟶
  𝒪_X` is left adjoint to the restriction of scalars.
* `AlgebraicGeometry.Space.etaleStructureRingSheafIso`: the isomorphism of sheaves of rings `f⁻¹𝒪_Y
  ≅ 𝒪_X` for `f` étale.
* `AlgebraicGeometry.Space.etaleModuleInverseImage`: the inverse image of modules along an étale
  morphism, as `𝒪_X`-modules.
* `AlgebraicGeometry.Space.restrictScalarsInvAdjunction`: the restriction of scalars along `𝒪_X ≅
  f⁻¹𝒪_Y` is left adjoint to that along `f⁻¹𝒪_Y ⟶ 𝒪_X`.
* `AlgebraicGeometry.Space.extendScalarsFSharpIsoRestrictScalarsInv`: for `f` étale, the extension
  of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X` is the restriction of scalars along its inverse.
* `AlgebraicGeometry.Space.modulePullbackIsoEtaleModuleInverseImage`: the pullback of modules along
  an étale morphism is the inverse image.

## Main results

* `AlgebraicGeometry.Space.modulePullbackIsoEtaleModuleInverseImage_unit_app`: the isomorphism
  `modulePullbackIsoEtaleModuleInverseImage` is compatible with the units of the adjunctions.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The extension of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X` is left adjoint to the restriction of scalars. -/
noncomputable def extendScalarsFSharpAdjunction :
    extendScalarsFSharp (smallEtaleRingedToposModulesHom B S hS f) ⊣
      SheafOfModules.restrictScalars
        (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage :=
  extendRestrictScalarsAdjunction.{u, u, u + 1} _
    (fSharpCommRing (smallEtaleRingedToposModulesHom B S hS f)) _ _

variable (hf : IsEtale B S hS f.hom)

include hf

/-- The isomorphism of sheaves of rings `f⁻¹𝒪_Y ≅ 𝒪_X` for `f` étale. -/
noncomputable def etaleStructureRingSheafIso :
    inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
        (smallEtaleRingedToposHom B S hS f).toToposHom
        (structureRingSheaf B S hS Y) ≅
      structureRingSheaf B S hS X :=
  (sheafCompose (SmallEtale.topology B S hS X.1)
    (forget₂ CommRingCat.{u} RingCat.{u})).mapIso (etaleStructureSheafIso B S hS f hf)

/-- The inverse image of modules along an étale morphism, as `𝒪_X`-modules. -/
noncomputable def etaleModuleInverseImage :
    Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y) ⋙
    SheafOfModules.restrictScalars (etaleStructureRingSheafIso B S hS f hf).inv

/-- The restriction of scalars along `𝒪_X ≅ f⁻¹𝒪_Y` is left adjoint to that along `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
noncomputable def restrictScalarsInvAdjunction :
    SheafOfModules.restrictScalars (etaleStructureRingSheafIso B S hS f hf).inv ⊣
      SheafOfModules.restrictScalars
        (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage :=
  (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
    (etaleStructureRingSheafIso B S hS f hf)).toAdjunction

/-- For `f` étale, the extension of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X` is the restriction of scalars along
its inverse. -/
noncomputable def extendScalarsFSharpIsoRestrictScalarsInv :
    extendScalarsFSharp (smallEtaleRingedToposModulesHom B S hS f) ≅
      SheafOfModules.restrictScalars (etaleStructureRingSheafIso B S hS f hf).inv :=
  (extendScalarsFSharpAdjunction B S hS f).leftAdjointUniq
    (restrictScalarsInvAdjunction B S hS f hf)

/-- The pullback of modules along an étale morphism is the inverse image. -/
@[stacks 03LV "pullback of modules is inverse image",
  stacks 03LW "the identification f^*G = f_small^{-1}G along an étale morphism"]
noncomputable def modulePullbackIsoEtaleModuleInverseImage :
    modulePullback B S hS f ≅ etaleModuleInverseImage B S hS f hf :=
  Functor.isoWhiskerLeft
    (inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y))
    (extendScalarsFSharpIsoRestrictScalarsInv B S hS f hf)

/-- The isomorphism `modulePullbackIsoEtaleModuleInverseImage` is compatible with the units of the
adjunctions. -/
@[stacks 03LV "canonical module comparison"]
theorem modulePullbackIsoEtaleModuleInverseImage_unit_app
    (G : Modules.{u, u} B S hS Y.1 Y.2) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (m : ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y)).obj G).val.obj U) :
    ((extendScalarsFSharpAdjunction B S hS f).unit.app
          ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS Y)).obj G) ≫
        (SheafOfModules.restrictScalars
          (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage).map
            ((modulePullbackIsoEtaleModuleInverseImage B S hS f hf).hom.app G)).val.app U m =
      m := by
  have hunit := Adjunction.unit_leftAdjointUniq_hom_app
    (extendScalarsFSharpAdjunction B S hS f) (restrictScalarsInvAdjunction B S hS f hf)
    ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y)).obj G)
  exact congrArg (fun q ↦ q.val.app U m) hunit

end AlgebraicGeometry.Space

end
