/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatSurjectiveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback
import Preliminaries.Tags.StacksAttribute

/-!
# Descent of Tor amplitude along flat surjective morphisms

Let `f : X ⟶ Y` be a flat and surjective morphism of locally ringed spaces. The pullback `f^*`
reflects zero modules, and an object of `D(O_Y)` has Tor amplitude in `[a, b]` if and only if its
derived pullback has.

## Main results

* `DCAG.Cohomology.TorAmplitude.FlatDescent.isZero_of_isZero_stalkBaseChange` and
  `DCAG.Cohomology.TorAmplitude.FlatDescent.isZero_of_isZero_modulePullback`: base change of stalks
  and pullback reflect zero modules.
* `DCAG.Cohomology.TorAmplitude.FlatDescent.hasTorAmplitude_derivedPullback_iff`: descent of Tor
  amplitude.

## References

* [The Stacks Project, Tag 09UD](https://stacks.math.columbia.edu/tag/09UD)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StrictlyPerfect RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.TorAmplitude.FlatDescent

universe u v

/-- A ring map which is isomorphic to a faithfully flat one is faithfully flat. -/
private theorem faithfullyFlat_of_ringEquiv_square {B B' A A' : Type v} [CommRing B]
    [CommRing B'] [CommRing A] [CommRing A'] {φ : B →+* A} {ψ : B' →+* A'} (eB : B ≃+* B')
    (eA : A ≃+* A') (hsq : eA.toRingHom.comp φ = ψ.comp eB.toRingHom)
    (hψ : ψ.FaithfullyFlat) : φ.FaithfullyFlat := by
  have hφ : φ = eA.symm.toRingHom.comp (ψ.comp eB.toRingHom) := by
    rw [← hsq]
    ext b
    simp
  rw [hφ]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.stableUnderComposition _ _
      (RingHom.FaithfullyFlat.of_bijective eB.bijective) hψ)
    (RingHom.FaithfullyFlat.of_bijective eA.symm.bijective)

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces which is flat at `x` and whose stalk map at `x`
is a local homomorphism of local rings. A module over the stalk of `O_Y` at `f x` is zero if its
base change to the stalk of `O_X` at `x` is zero. -/
theorem isZero_of_isZero_stalkBaseChange {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (f : X ⟶ Y) (x : X.carrier) (hflat : AlgebraicGeometry.IsFlatAt f x)
    (hloc : IsLocalHom (f.hom.stalkMap x).hom)
    (hY : IsLocalRing (Y.presheaf.stalk (f.hom.base x)))
    (hX : IsLocalRing (X.presheaf.stalk x))
    (M : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing Y).obj (f.hom.base x)))
    (hM : IsZero ((DCAG.RingedSpace.stalkBaseChange f x).obj M)) : IsZero M := by
  let := DCAG.RingedSpace.structureStalkCommRing Y (f.hom.base x)
  let := DCAG.RingedSpace.structureStalkCommRing X x
  have hff : (DCAG.RingedSpace.stalkRingMap f x).hom.FaithfullyFlat :=
    faithfullyFlat_of_ringEquiv_square (ψ := (f.hom.stalkMap x).hom)
      (DCAG.RingedSpace.ringStalkCommIso Y (f.hom.base x)).ringCatIsoToRingEquiv
      (DCAG.RingedSpace.ringStalkCommIso X x).ringCatIsoToRingEquiv
      (RingHom.ext fun r ↦ congrArg (fun g ↦ (ConcreteCategory.hom g) r)
        (DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso f x))
      (faithfullyFlat_of_flat_of_isLocalHom _ hflat)
  algebraize [(DCAG.RingedSpace.stalkRingMap f x).hom]
  exact (DCAG.TorAmplitude.FaithfullyFlat.isZero_extendScalars_iff M).1 hM

/-- Let `f : X ⟶ Y` be a surjective morphism of ringed spaces such that base change along each of
its stalk maps reflects zero modules. An `O_Y`-module is zero if its pullback is zero. -/
theorem isZero_of_isZero_modulePullback {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (f : X ⟶ Y) (hsurj : Function.Surjective f.hom.base)
    (hff : ∀ (x : X.carrier) (M : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing Y).obj (f.hom.base x))),
      IsZero ((DCAG.RingedSpace.stalkBaseChange f x).obj M) → IsZero M)
    (G : _root_.SheafOfModules.{u} (structureSheafRing Y))
    (hG : IsZero ((modulePullback f).obj G)) : IsZero G := by
  refine (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj _ G).2
    fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact hff x _ ((Functor.map_isZero (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (structureSheafRing X) x) hG).of_iso
      ((DCAG.RingedSpace.stalkModulePullbackFunctorIso f x).app G).symm)

attribute [local instance] HasDerivedCategory.standard

/-- Let `f` be flat. The pullback of `H^i(E ⊗^L F[0])` is `H^i(Lf^*E ⊗^L (f^*F)[0])`. -/
private noncomputable def pullbackHomologyTensorIso {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (f : X ⟶ Y) (hflat : AlgebraicGeometry.IsFlat f)
    (E : DerivedCategory (OXMod.{u, u} Y)) (F : OXMod.{u, u} Y) (i : ℤ) :
    (modulePullback f).obj ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y) i).obj
        (((derTensor Y).tensor.obj E).obj
          ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) 0).obj F))) ≅
      (DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj
        (((derTensor X).tensor.obj ((derivedPullback f).obj E)).obj
          ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj ((modulePullback f).obj F))) :=
  have := preservesFiniteLimits_modulePullback_of_isFlat f hflat
  have := preservesFiniteColimits_modulePullback f
  let e := DerivedOpenImmersion.derivedPullbackIsoMapDerivedCategory f
  let F' := (DerivedCategory.singleFunctor (OXMod.{u, u} Y) 0).obj F
  (((modulePullback f).mapDerivedCategoryHomologyIso i).app _).symm ≪≫
    (DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso (e.symm.app _ ≪≫
      (DerivedPullbackTensor.derivedPullbackTensorIso f).app (E, F') ≪≫
      ((derTensor X).tensor.obj ((derivedPullback f).obj E)).mapIso
        (e.app F' ≪≫ ((modulePullback f).mapDerivedCategorySingleFunctor 0).app F))

/-- Let `f : X ⟶ Y` be a flat and surjective morphism of locally ringed spaces. An object `E` of
`D(O_Y)` has Tor amplitude in `[a, b]` if and only if `Lf^*E` has. -/
@[stacks 09UD]
theorem hasTorAmplitude_derivedPullback_iff {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    (hsurj : Function.Surjective f.base) (hflat : AlgebraicGeometry.IsFlat f.toShHom)
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (a b : ℤ) :
    HasTorAmplitude Y.toRingedSpace E a b ↔
      HasTorAmplitude X.toRingedSpace ((derivedPullback f.toShHom).obj E) a b := by
  refine ⟨Pullback.hasTorAmplitude_derivedPullback f.toShHom E a b, fun hE F i hi ↦ ?_⟩
  exact isZero_of_isZero_modulePullback f.toShHom hsurj
    (fun x ↦ isZero_of_isZero_stalkBaseChange f.toShHom x (hflat x)
      (LocallyRingedSpace.isLocalHomStalkMap f x) (Y.isLocalRing _) (X.isLocalRing x)) _
    ((hE ((modulePullback f.toShHom).obj F) i hi).of_iso
      (pullbackHomologyTensorIso f.toShHom hflat E F i))

end DCAG.Cohomology.TorAmplitude.FlatDescent

end
