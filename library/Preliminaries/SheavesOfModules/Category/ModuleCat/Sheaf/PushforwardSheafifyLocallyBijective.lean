/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardSheafifyLocallyBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.Bifunctor
import all Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras

/-!
# Sheafification of a direct image of presheaves of modules

## Main results

*
  `PushforwardSheafification.isIso_pushforwardSheafifyHom_of_isLocallyBijective`:
  the sheafification of the direct image of `P` is the direct image of its sheafification if the
  direct image of the morphism of `P` into its sheafification is locally bijective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
  AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction

universe w t v u v' u'

attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

namespace DCAG.SheafOfModules.PushforwardSheafification

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D} (G : C ⥤ D)
  [G.IsContinuous J K] (R : Sheaf K RingCat.{t})

variable [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (P : PresheafOfModules.{w} R.obj)
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sheafification of the direct image of `P` is the direct image of its sheafification if the
direct image of the morphism of `P` into its sheafification is locally bijective. -/
theorem isIso_pushforwardSheafifyHom_of_isLocallyBijective
    (hinj : Presheaf.IsLocallyInjective J (pushforwardToSheafify.{w} J G R P))
    (hsurj : Presheaf.IsLocallySurjective J (pushforwardToSheafify.{w} J G R P)) :
    IsIso (pushforwardSheafifyHom.{w} J G R P) :=
  SliceSheafification.isIso_sheafificationHomEquiv_symm.{w}
    (R₀ := (pushforwardRingSheaf J G R).obj) (Rs := pushforwardRingSheaf J G R)
    (P := (presheafPushforwardFunctor.{w} J G R).obj P)
    (T := (sheafPushforwardFunctor.{w} J G R).obj
      ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P))
    (𝟙 (pushforwardRingSheaf J G R).obj) (pushforwardUnit.{w} J G R P) hinj hsurj

end DCAG.SheafOfModules.PushforwardSheafification

end
