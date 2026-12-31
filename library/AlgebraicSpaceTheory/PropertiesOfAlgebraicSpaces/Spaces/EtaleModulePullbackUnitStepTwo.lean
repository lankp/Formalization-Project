/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitStepTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge

/-!
# The unit of the pullback of modules on sheaves of sets

Let $f : X → Y$ be a morphism of algebraic spaces and $M$ an $𝒪_Y$-module. The unit $M → f_*f^*M$
is, as a map of sheaves of sets, adjoint to the map $x ↦ 1 ⊗ x$ from $f^{-1}M$ to $f^*M$.

## Main results

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.moduleSheafFunctor_map_ofNatIsoRight_unit_app`: the
  statement for a morphism of ringed topoi and a functor equal to the direct image.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePullbackAdjunction_unit_app`: the statement
  for a morphism of algebraic spaces.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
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

/-- Let `f` be a morphism of ringed topoi, let `P` be a functor equal to the direct image $f_*$ of
modules, and transport the adjunction of $f^*$ and $f_*$ to `P`. On sheaves of sets, its unit is
adjoint to the map $x ↦ 1 ⊗ x$ from $f^{-1}M$ to $f^*M$, followed by the equality $f_* = P$. -/
theorem moduleSheafFunctor_map_ofNatIsoRight_unit_app
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (h : f.pushforwardModules = P)
    (I : DCAG.Sheaves.RingedToposModules.pushforwardModules f.toRingedToposModulesHom ≅ P)
    (hI : I = f.pushforwardModulesIso ≪≫ eqToIso h)
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
            f.toRingedToposModulesHom).ofNatIsoRight I).unit.app M) =
      f.toToposHom.adj.homEquiv _ _ (pullbackScalarUnit f M) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((eqToIso h).hom.app
            (f.toRingedToposModulesHom.pullbackModules.obj M)) := by
  subst hI
  have h1 : ((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
        f.toRingedToposModulesHom).ofNatIsoRight
          (f.pushforwardModulesIso ≪≫ eqToIso h)).unit.app M =
      f.pullbackAdjPushforwardModulesViaComparison.unit.app M ≫
        (eqToIso h).hom.app
          (f.toRingedToposModulesHom.pullbackModules.obj M) := by
    rw [Adjunction.unit_app_ofNatIsoRight]
    exact (Category.assoc _ _ _).symm
  rw [h1, (Sheaf.moduleSheafFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map_comp]
  exact congrArg
    (fun k ↦ k ≫ (Sheaf.moduleSheafFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
      ((eqToIso h).hom.app (f.toRingedToposModulesHom.pullbackModules.obj M)))
    (moduleSheafFunctor_map_pullbackUnit f M)

end DCAG.Sheaves.GradedAlgebraEssentiallySmall

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The adjunction of pullback and pushforward of modules on algebraic spaces is that of the
morphism of small étale ringed topoi, transported along
`AlgebraicGeometry.Space.modulePushforwardIso`. -/
theorem modulePullbackAdjunction_eq_ofNatIsoRight :
    modulePullbackAdjunction B S hS f =
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
        (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom).ofNatIsoRight
          (modulePushforwardIso B S hS f) := rfl

/-- On sheaves of sets, the equality of the two forms of the direct image of modules is the
identity. -/
theorem moduleSheafFunctor_map_eqToIso_pushforwardModules_eq_modulePushforward
    (N : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS Y).O)).map
        ((eqToIso (pushforwardModules_eq_modulePushforward B S hS f)).hom.app N) =
      CategoryStruct.id ((smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X N)) :=
  (moduleSheafFunctor_map_eqToIso_hom_app
    (pushforwardModules_eq_modulePushforward B S hS f) N).trans rfl

/-- On sheaves of sets, the unit of the adjunction of $f^*$ and $f_*$, transported along
`AlgebraicGeometry.Space.modulePushforwardIso`, is adjoint to $x ↦ 1 ⊗ x$, followed by the equality
of the two forms of the direct image. -/
theorem moduleSheafFunctor_map_ofNatIsoRight_modulePushforwardIso_unit_app
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Y).O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS Y).O)).map
        (((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
            (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom).ofNatIsoRight
              (modulePushforwardIso B S hS f)).unit.app M) =
      (smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv _ _
          (pullbackScalarUnit (smallEtaleRingedToposHom B S hS f) M) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedTopos B S hS Y).O)).map
          ((eqToIso (pushforwardModules_eq_modulePushforward B S hS f)).hom.app
            ((smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom.pullbackModules.obj M)) :=
  DCAG.Sheaves.GradedAlgebraEssentiallySmall.moduleSheafFunctor_map_ofNatIsoRight_unit_app
    (smallEtaleRingedToposHom B S hS f) (modulePushforward B S hS f)
    (pushforwardModules_eq_modulePushforward B S hS f) (modulePushforwardIso B S hS f)
    (modulePushforwardIso_eq_eqToIso B S hS f) M

/-- On sheaves of sets, the unit $M → f_*f^*M$ is adjoint to $x ↦ 1 ⊗ x$, followed by the equality
of the two forms of the direct image. -/
theorem moduleSheafFunctor_map_modulePullbackAdjunction_unit_app_comp
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Y).O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS Y).O)).map
        ((modulePullbackAdjunction B S hS f).unit.app M) =
      (smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv _ _
          (pullbackScalarUnit (smallEtaleRingedToposHom B S hS f) M) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedTopos B S hS Y).O)).map
          ((eqToIso (pushforwardModules_eq_modulePushforward B S hS f)).hom.app
            ((smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom.pullbackModules.obj M)) :=
  (congrArg
      (fun adj : modulePullback B S hS f ⊣ modulePushforward B S hS f ↦
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS Y).O)).map (adj.unit.app M))
      (modulePullbackAdjunction_eq_ofNatIsoRight B S hS f)).trans
    (moduleSheafFunctor_map_ofNatIsoRight_modulePushforwardIso_unit_app B S hS f M)

/-- On sheaves of sets, the unit $M → f_*f^*M$ is adjoint to the map $x ↦ 1 ⊗ x$ from $f^{-1}M$ to
$f^*M$. -/
theorem moduleSheafFunctor_map_modulePullbackAdjunction_unit_app
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Y).O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS Y).O)).map
        ((modulePullbackAdjunction B S hS f).unit.app M) =
      (smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv _ _
        (pullbackScalarUnit (smallEtaleRingedToposHom B S hS f) M) :=
  (moduleSheafFunctor_map_modulePullbackAdjunction_unit_app_comp B S hS f M).trans
    ((congrArg
        (fun k ↦ (smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv _ _
          (pullbackScalarUnit (smallEtaleRingedToposHom B S hS f) M) ≫ k)
        (moduleSheafFunctor_map_eqToIso_pushforwardModules_eq_modulePushforward B S hS f
          ((smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom.pullbackModules.obj
            M))).trans
      (Category.comp_id _))

end AlgebraicGeometry.Space

end
