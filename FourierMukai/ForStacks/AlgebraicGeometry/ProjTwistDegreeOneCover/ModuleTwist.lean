/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeVeryAmple.TensorModules
public import StacksFrontier.AlgebraicGeometry.ProjStalkGlobalSections.SheafMapIsIso
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic

/-!
# The twist of the sheaf of a graded module, with values in an isomorphic graded module

Let `S` be a graded ring and `M` a graded `S`-module.  AxiomMath's
`Stacks.AlgebraicGeometry.ProjShifted.moduleTwistMap` is the canonical morphism
`M~ ⊗ 𝒪(m) ⟶ M(m)~` on `Proj S`, an isomorphism if the opens `D₊(f)`, `f` of degree one, cover
`Proj S` ([Stacks, Tag 01MT]).  This file composes it with the isomorphism `N~ ≅ M(m)~` attached
to an isomorphism of graded modules `N ≅ M(m)`, and computes it on sections.

## Main definitions

In the namespace `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover`:

* `associatedModuleSheafIsoOfBijective`: a graded linear map that is bijective in each degree
  gives an isomorphism of the associated sheaves.
* `moduleTwistHom`: AxiomMath's morphism `M~ ⊗ 𝒪(m) ⟶ M(m)~`, between modules on the scheme
  `Proj S`.
* `moduleTwistHomOfBijective`: the morphism `M~ ⊗ 𝒪(m) ⟶ N~` for `N ≅ M(m)`.

## Main results

* `isIso_moduleTwistHomOfBijective`: it is an isomorphism if the degree-one opens cover.
* `map_moduleTwistHomOfBijective_tmulSection`: its value on `a ⊗ b` in the fibers.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality Stacks.GradedLocalization
open Stacks.RelativeVeryAmple

namespace Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover

attribute [local instance] ProjectiveSpectrum.isPrime

variable {S M N : Type u} {σ τ υ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [AddCommGroup M] [Module S M] [SetLike τ M] [AddSubgroupClass τ M]
  (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒮 ℳ]
  [AddCommGroup N] [Module S N] [SetLike υ N] [AddSubgroupClass υ N]
  (𝒩 : ℤ → υ) [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul 𝒮 𝒩]

section Iso

variable (φ : N →ₗ[S] M) (hφ : ∀ i (n : N), n ∈ 𝒩 i → φ n ∈ ℳ i)
  (hinj : ∀ j n, n ∈ 𝒩 j → φ n = 0 → n = 0)
  (hsurj : ∀ j y, y ∈ ℳ j → ∃ n, n ∈ 𝒩 j ∧ φ n = y)

/-- The isomorphism `N~ ≅ M~` of modules on `Proj S` attached to a linear map `N ⟶ M` of graded
`S`-modules that is bijective in each degree. -/
def associatedModuleSheafIsoOfBijective :
    (associatedModuleSheaf 𝒮 𝒩 : (AlgebraicGeometry.Proj 𝒮).Modules) ≅
      associatedModuleSheaf 𝒮 ℳ :=
  haveI := ProjStalkGlobalSections.isIso_associatedModuleSheafMap_of_eventually_bijective
    𝒮 𝒩 ℳ φ hφ (N₀ := 0) (fun j _ ↦ hinj j) fun j _ ↦ hsurj j
  asIso (associatedModuleSheafMap 𝒮 𝒩 ℳ φ hφ)

/-- The isomorphism `N~ ≅ M~` is the localization of `N ⟶ M` in each fiber. -/
theorem associatedModuleSheafIsoOfBijective_hom_app_val
    (U : Opens (ProjectiveSpectrum.top 𝒮)) (n : moduleSections 𝒮 𝒩 U) (x : U) :
    (((associatedModuleSheafIsoOfBijective 𝒮 ℳ 𝒩 φ hφ hinj hsurj).hom.val.app (op U)).hom n).1 x =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (n.1 x) :=
  rfl

include hφ hinj hsurj in
/-- Sections of `N~` with the same images in the fibers of `M~` are equal. -/
theorem moduleSections_ext_of_bijective {U : Opens (ProjectiveSpectrum.top 𝒮)}
    {n n' : moduleSections 𝒮 𝒩 U}
    (h : ∀ x : U, LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (n.1 x) =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (n'.1 x)) :
    n = n' := by
  let κ := associatedModuleSheafIsoOfBijective 𝒮 ℳ 𝒩 φ hφ hinj hsurj
  have hκ : Function.LeftInverse (κ.inv.val.app (op U)).hom (κ.hom.val.app (op U)).hom := fun y ↦
    congrArg (fun k : (associatedModuleSheaf 𝒮 𝒩 : (AlgebraicGeometry.Proj 𝒮).Modules) ⟶
      associatedModuleSheaf 𝒮 𝒩 ↦ (k.val.app (op U)).hom y) κ.hom_inv_id
  exact hκ.injective (Subtype.ext (funext h))

end Iso

variable (m : ℤ)

/-- The canonical morphism `M~ ⊗ 𝒪(m) ⟶ M(m)~` of modules on `Proj S`, AxiomMath's
`Stacks.AlgebraicGeometry.ProjShifted.moduleTwistMap`. -/
def moduleTwistHom :
    tensorModules (AlgebraicGeometry.Proj 𝒮)
        (associatedModuleSheaf 𝒮 ℳ : (AlgebraicGeometry.Proj 𝒮).Modules)
        (ProjectiveSpectrum.Proj.twistingSheaf 𝒮 m) ⟶
      (associatedModuleSheaf 𝒮 (Stacks.GradedModule.shiftedGrading ℳ m) :
        (AlgebraicGeometry.Proj 𝒮).Modules) :=
  ProjShifted.moduleTwistMap 𝒮 ℳ m

/-- `M~ ⊗ 𝒪(m) ⟶ M(m)~` is an isomorphism if the opens `D₊(f)`, `f` of degree one, cover `Proj S`
([Stacks, Tag 01MT]). -/
theorem isIso_moduleTwistHom (h : DegreeOneCover 𝒮) : IsIso (moduleTwistHom 𝒮 ℳ m) :=
  isIso_moduleTwistMap 𝒮 ℳ h m

/-- The value of `M~ ⊗ 𝒪(m) ⟶ M(m)~` on `a ⊗ b` is `b a`, in each fiber. -/
theorem moduleTwistHom_tmulSection (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 ℳ U) (b : moduleSections 𝒮 (twistGrading (S := S) 𝒮 m) U) (x : U) :
    (((moduleTwistHom 𝒮 ℳ m).val.app (op U)).hom
      (RelativeVeryAmple.tmulSection (X := AlgebraicGeometry.Proj 𝒮) (associatedModuleSheaf 𝒮 ℳ)
        (ProjectiveSpectrum.Proj.twistingSheaf 𝒮 m) (op U) a b)).1 x = b.1 x • a.1 x :=
  ModuleTwistIso.moduleTwistMap_tmul 𝒮 ℳ m U a b x

variable (φ : N →ₗ[S] M)
  (hφ : ∀ i (n : N), n ∈ 𝒩 i → φ n ∈ Stacks.GradedModule.shiftedGrading ℳ m i)
  (hinj : ∀ j n, n ∈ 𝒩 j → φ n = 0 → n = 0)
  (hsurj : ∀ j y, y ∈ Stacks.GradedModule.shiftedGrading ℳ m j → ∃ n, n ∈ 𝒩 j ∧ φ n = y)

/-- The morphism `M~ ⊗ 𝒪(m) ⟶ N~` of modules on `Proj S` for a graded module `N` with a linear
map `N ⟶ M` that is bijective from the degree `j` of `N` to the degree `j + m` of `M`. -/
def moduleTwistHomOfBijective :
    tensorModules (AlgebraicGeometry.Proj 𝒮)
        (associatedModuleSheaf 𝒮 ℳ : (AlgebraicGeometry.Proj 𝒮).Modules)
        (ProjectiveSpectrum.Proj.twistingSheaf 𝒮 m) ⟶
      (associatedModuleSheaf 𝒮 𝒩 : (AlgebraicGeometry.Proj 𝒮).Modules) :=
  moduleTwistHom 𝒮 ℳ m ≫
    (associatedModuleSheafIsoOfBijective 𝒮 (Stacks.GradedModule.shiftedGrading ℳ m) 𝒩
      φ hφ hinj hsurj).inv

/-- `M~ ⊗ 𝒪(m) ⟶ N~` is an isomorphism if the opens `D₊(f)`, `f` of degree one, cover `Proj S`. -/
theorem isIso_moduleTwistHomOfBijective (h : DegreeOneCover 𝒮) :
    IsIso (moduleTwistHomOfBijective 𝒮 ℳ 𝒩 m φ hφ hinj hsurj) :=
  IsIso.comp_isIso' (isIso_moduleTwistHom 𝒮 ℳ m h) (Iso.isIso_inv _)

/-- The image in the fibers of `M` of the value of `M~ ⊗ 𝒪(m) ⟶ N~` on `a ⊗ b` is `b a`. -/
theorem map_moduleTwistHomOfBijective_tmulSection (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 ℳ U) (b : moduleSections 𝒮 (twistGrading (S := S) 𝒮 m) U) (x : U) :
    LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ
        ((((moduleTwistHomOfBijective 𝒮 ℳ 𝒩 m φ hφ hinj hsurj).val.app (op U)).hom
          (RelativeVeryAmple.tmulSection (X := AlgebraicGeometry.Proj 𝒮) (associatedModuleSheaf 𝒮 ℳ)
            (ProjectiveSpectrum.Proj.twistingSheaf 𝒮 m) (op U) a b)).1 x) =
      b.1 x • a.1 x :=
  (congrArg (fun k ↦ ((k.val.app (op U)).hom
      (RelativeVeryAmple.tmulSection (X := AlgebraicGeometry.Proj 𝒮) (associatedModuleSheaf 𝒮 ℳ)
        (ProjectiveSpectrum.Proj.twistingSheaf 𝒮 m) (op U) a b)).1 x)
    ((Iso.comp_inv_eq (associatedModuleSheafIsoOfBijective 𝒮
      (Stacks.GradedModule.shiftedGrading ℳ m) 𝒩 φ hφ hinj hsurj)).mp rfl).symm).trans
    (moduleTwistHom_tmulSection 𝒮 ℳ m U a b x)

end Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover
