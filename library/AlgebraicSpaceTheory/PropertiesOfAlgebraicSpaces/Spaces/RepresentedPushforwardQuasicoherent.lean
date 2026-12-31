/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedPushforwardQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange

/-!
# Quasi-coherence of the direct image along a morphism of schemes

Let `g : T' ⟶ T` be a morphism of the big fppf site over `S`. The direct image of modules along the
morphism of algebraic spaces represented by `g` is the direct image on the small étale sites of the
schemes. So its quasi-coherence is a statement about schemes.

## Main definitions

* `AlgebraicGeometry.Space.representedModulePushforwardObjIso`: the comparison of the direct images.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_representedSpaceMap_iff`

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

/-- The direct image of a module along the morphism of algebraic spaces represented by `g` is its
direct image on the small étale sites of the schemes. -/
noncomputable def representedModulePushforwardObjIso
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS T')) :
    representedSmallEtaleModule B S hS T
        ((SheafOfModules.pushforward.{u} (representedSchemeStructureMapRing B S hS g)).obj M) ≅
      (modulePushforward B S hS (representedSpaceMap B S hS g)).obj
        (representedSmallEtaleModule B S hS T' M) :=
  (representedModulePushforwardSquareIso B S hS g
    (relativelyRepresentable_yoneda_map B S hS g)).app M

/-- Let `M` be a module on the small étale site of the scheme `T'`. Its direct image along `g` as a
morphism of algebraic spaces is quasi-coherent if and only if its direct image as a morphism of
schemes is. -/
theorem isQuasicoherentOnSite_modulePushforward_representedSmallEtaleModule_iff
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS T')) :
    ((modulePushforward B S hS (representedSpaceMap B S hS g)).obj
        (representedSmallEtaleModule B S hS T' M)).IsQuasicoherentOnSite ↔
      ((SheafOfModules.pushforward.{u} (representedSchemeStructureMapRing B S hS g)).obj
        M).IsQuasicoherentOnSite := by
  rw [← isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T]
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      (representedModulePushforwardObjIso B S hS g M).symm,
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (representedModulePushforwardObjIso B S hS g M)⟩

/-- Let `F` be a module on the algebraic space represented by `T'`. Its direct image along `g` is
quasi-coherent if and only if the direct image of the corresponding module on the small étale site
of the scheme `T'` is. -/
theorem isQuasicoherentOnSite_modulePushforward_representedSpaceMap_iff
    (F : Modules.{u, u} B S hS (yoneda.obj T')
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')) :
    ((modulePushforward B S hS (representedSpaceMap B S hS g)).obj F).IsQuasicoherentOnSite ↔
      ((SheafOfModules.pushforward.{u} (representedSchemeStructureMapRing B S hS g)).obj
        ((representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
          F)).IsQuasicoherentOnSite := by
  have e : representedSmallEtaleModule B S hS T'
      ((representedSmallEtaleModuleEquivalence B S hS T').inverse.obj F) ≅ F :=
    (representedSmallEtaleModuleEquivalence B S hS T').counitIso.app F
  rw [← isQuasicoherentOnSite_modulePushforward_representedSmallEtaleModule_iff B S hS g]
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((modulePushforward B S hS (representedSpaceMap B S hS g)).mapIso e).symm,
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((modulePushforward B S hS (representedSpaceMap B S hS g)).mapIso e)⟩

end AlgebraicGeometry.Space
