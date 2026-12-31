/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitStepThree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitStepTwo
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUnitEssentiallySmall

/-!
# The map from the inverse image to the étale restriction

Let $f : X → Y$ be an étale morphism of algebraic spaces and $M$ an $𝒪_Y$-module. The composite
$f^{-1}M → f^*M ≅ M|_X$ of $x ↦ 1 ⊗ x$ with the isomorphism of the pullback with étale restriction
is the isomorphism $f^{-1}M ≅ M|_X$ of sheaves of sets.

## Main results

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.pullbackScalarUnit_comp_moduleSheafFunctor_map`: the
  composite of $x ↦ 1 ⊗ x$ with a morphism out of the pullback, for a morphism of ringed topoi.
* `AlgebraicGeometry.Space.pullbackScalarUnit_comp_modulePullbackIsoEtaleModulePullback`: the
  statement above.

## References

* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe w v u₁

variable {X Y : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : AlgebraicGeometry.RingedToposHom X Y)

/-- For a morphism `f` of ringed topoi and a morphism $ψ : f^*M → N$ of modules, the map $x ↦ 1 ⊗ x$
followed by `ψ` is, on sheaves of sets, the unit of extension of scalars followed by the restriction
of scalars of `ψ`. -/
theorem pullbackScalarUnit_comp_moduleSheafFunctor_map
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    {N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (ψ : f.toRingedToposModulesHom.pullbackModules.obj M ⟶ N) :
    pullbackScalarUnit f M ≫
        (Sheaf.moduleSheafFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map ψ =
      (Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
        ((scalarAdjunction f).unit.app
            ((inverseImageModules f.toToposHom
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj M) ≫
          (SheafOfModules.restrictScalars
            f.toRingedToposModulesHom.fSharpInverseImage).map ψ) :=
  (((Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map_comp _ _).trans
      (congrArg (fun k ↦ pullbackScalarUnit f M ≫ k)
        (moduleSheafFunctor_map_restrictScalars_map
          f.toRingedToposModulesHom.fSharpInverseImage ψ))).symm

end DCAG.Sheaves.GradedAlgebraEssentiallySmall

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

include hf

/-- The isomorphism $f^{-1}M ≅ M|_X$ of modules over $f^{-1}𝒪_Y$ is, on sheaves of sets, the
isomorphism of the inverse image with étale restriction. -/
theorem moduleSheafFunctor_map_etaleModuleInverseImageIsoRestrictionTransport_hom_app
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS Y))).map
        ((etaleModuleInverseImageIsoRestrictionTransport B S hS f hf).hom.app M) =
      (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
        (moduleSetSheaf B S hS Y M) := rfl

omit hf in
/-- The units of `DCAG.Sheaves.GradedAlgebraEssentiallySmall.scalarAdjunction` and of
`AlgebraicGeometry.Space.extendScalarsFSharpAdjunction` are equal at $f^{-1}M$. -/
theorem scalarAdjunction_unit_app_eq_extendScalarsFSharpAdjunction_unit_app
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (scalarAdjunction (smallEtaleRingedToposHom B S hS f)).unit.app
        ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS Y)).obj M) =
      (extendScalarsFSharpAdjunction B S hS f).unit.app
        ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS Y)).obj M) := rfl

/-- The unit of extension of scalars at $f^{-1}M$ followed by $f^*M ≅ M|_X$ is, on sheaves of sets,
the isomorphism $f^{-1}M ≅ M|_X$. -/
theorem moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_comp
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS Y))).map
        ((extendScalarsFSharpAdjunction B S hS f).unit.app
            ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
              (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS Y)).obj M) ≫
          (SheafOfModules.restrictScalars
            (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage).map
              ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)) =
      (Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS Y))).map
        ((etaleModuleInverseImageIsoRestrictionTransport B S hS f hf).hom.app M) :=
  CategoryTheory.Sheaf.hom_ext_sections (fun U s ↦
    modulePullbackIsoEtaleModulePullback_unit_app B S hS f hf M U s)

/-- The composite of $x ↦ 1 ⊗ x$ from $f^{-1}M$ to $f^*M$ with $f^*M ≅ M|_X$ is the isomorphism
$f^{-1}M ≅ M|_X$ of sheaves of sets. -/
theorem pullbackScalarUnit_comp_modulePullbackIsoEtaleModulePullback
    (M : Modules.{u, u} B S hS Y.1 Y.2) :
    pullbackScalarUnit (smallEtaleRingedToposHom B S hS f) M ≫
        (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map
          ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M) =
      (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
        (moduleSetSheaf B S hS Y M) :=
  (((pullbackScalarUnit_comp_moduleSheafFunctor_map (smallEtaleRingedToposHom B S hS f) M
        ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)).trans
      (congrArg
        (fun a ↦ (Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
              (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS Y))).map
            (a ≫ (SheafOfModules.restrictScalars
              (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage).map
                ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)))
        (scalarAdjunction_unit_app_eq_extendScalarsFSharpAdjunction_unit_app B S hS f
          M))).trans
      (moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_comp B S hS f hf M)).trans
    (moduleSheafFunctor_map_etaleModuleInverseImageIsoRestrictionTransport_hom_app B S hS f hf M)

end AlgebraicGeometry.Space

end
