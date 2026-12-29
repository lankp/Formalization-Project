/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedQuasicoherentDerivedSquare
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorAnyModel
public import Preliminaries.CohomologyOnSites.Monoidal.InterfaceDerivedTensorComparison
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryCone

/-!
# Tensor products with derived pullbacks on the étale and the Zariski site of a scheme

Let `g : V ⟶ U` be a morphism of schemes, regarded as a morphism of algebraic spaces, `g_0` the
same morphism on Zariski sites, and `ε` the comparison of the small étale with the Zariski site.
For `E ∈ D_qc(V)` and `N ∈ D_qc(U)` on the Zariski sites, `E ⊗^L Lg_0^*N` is bounded if and only if
`Lε^*E ⊗^L Lg^*Lε^*N` is.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiDerivedPullbackTensorPullbackIso`: the isomorphism
  `Lε^*(E ⊗^L Lg_0^*N) ≅ Lε^*E ⊗^L Lg^*Lε^*N`.

## Main results

* `AlgebraicGeometry.Space.isBounded_representedZariskiDerivedPullback_obj_iff`: `K ∈ D_qc(U)` is
  bounded if and only if `Lε^*K` is.
* `AlgebraicGeometry.Space.isBounded_representedZariskiTensorPullback_iff`: the statement on
  `E ⊗^L Lg_0^*N` above.

## Implementation notes

`Lε^*` commutes with derived tensor products (Stacks 07A4, AxiomMath's
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso`) and with derived pullbacks
(Stacks 08GH, AxiomMath's
`AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso`).  The functor `ε^*` is
exact and reflects zero objects among quasi-coherent modules.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Cohomology.DerivedPullbackOfToposHom

universe u

noncomputable section

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {V U : BigFppfOver B S hS} (g : V ⟶ U)

/-- The derived category `D(𝒪_{U_0})` of modules on the Zariski site of the scheme `U_0`
underlying an object `U` of the site.  An abbreviation, so that the instances of `DerivedCategory`
are found. -/
abbrev RepresentedZariskiDerived (U : BigFppfOver B S hS) : Type (u + 1) :=
  DerivedCategory (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (J := (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedTopos.J)
      (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedTopos.O))

/-- The derived tensor product on `D(𝒪_{U_0})`, for the ringed site of the Zariski topology of
`U_0`.  An abbreviation, so that the lemmas on the functors it is composed of apply. -/
abbrev representedZariskiDerivedTensor (U : BigFppfOver B S hS) :
    RepresentedZariskiDerived U ⥤ RepresentedZariskiDerived U ⥤ RepresentedZariskiDerived U :=
  (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u, u, u + 1}
    (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedSite).tensor

/-- `Lε^*(E ⊗^L N) ≅ Lε^*E ⊗^L Lε^*N` for the comparison `ε` of the small étale and the
Zariski ringed topos of `U` (Stacks 07A4), naturally in `E` and `N`. -/
def representedZariskiDerivedPullbackTensorIso (U : BigFppfOver B S hS) :
    Functor.uncurry.obj (representedZariskiDerivedTensor U) ⋙
        representedZariskiDerivedPullback B S hS U ≅
      (representedZariskiDerivedPullback B S hS U).prod
          (representedZariskiDerivedPullback B S hS U) ⋙
        Functor.uncurry.obj (smallEtaleDerivedTensor B S hS (representedSpace U)) :=
  derivedPullbackTensorIso (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)
    (smallEtaleDerivedTensorProduct B S hS (representedSpace U))
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u, u, u + 1}
      (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedSite)

/-- The derived pullback `Lg_0^* : D(𝒪_{U_0}) ⥤ D(𝒪_{V_0})`, for `g_0` read as a morphism of
Zariski ringed topoi.  An abbreviation, so that the lemmas on the functors it is composed of
apply. -/
abbrev representedZariskiToposDerivedPullback :
    RepresentedZariskiDerived U ⥤ RepresentedZariskiDerived V :=
  derivedPullback
    (X := (representedSchemeRepresentedZariskiRingedToposHom B S hS V).zariskiRingedTopos)
    (Y := (representedSchemeRepresentedZariskiRingedToposHom B S hS U).zariskiRingedTopos)
    (B.inclusion.map g.left).zariskiRingedToposHom

/-- `Lε^*(E ⊗^L Lg_0^*N) ≅ Lε^*E ⊗^L Lg^*Lε^*N` for `g : V ⟶ U`: `Lε^*` commutes with the derived
tensor product (Stacks 07A4) and with derived pullbacks (Stacks 08GH). -/
def representedZariskiDerivedPullbackTensorPullbackIso (E : RepresentedZariskiDerived V)
    (N : RepresentedZariskiDerived U) :
    (representedZariskiDerivedPullback B S hS V).obj
        (((representedZariskiDerivedTensor V).obj E).obj
          ((representedZariskiToposDerivedPullback g).obj N)) ≅
      ((smallEtaleDerivedTensor B S hS (representedSpace V)).obj
        ((representedZariskiDerivedPullback B S hS V).obj E)).obj
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj
            ((representedZariskiDerivedPullback B S hS U).obj N)) :=
  (representedZariskiDerivedPullbackTensorIso V).app
      (E, (representedZariskiToposDerivedPullback g).obj N) ≪≫
    ((smallEtaleDerivedTensor B S hS (representedSpace V)).obj
        ((representedZariskiDerivedPullback B S hS V).obj E)).mapIso
      ((representedZariskiToposDerivedPullbackCompIso B S hS g).symm.app N)

/-- A quasi-coherent module `F` on the Zariski site is zero if and only if its pullback `ε^*F` to
the small étale site is. -/
theorem isZero_representedZariskiModulePullback_obj_iff
    {F : (representedSchemeRepresentedZariskiRingedToposHom B S hS U).Modules}
    (hF : F.IsQuasicoherent) :
    IsZero ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).obj F) ↔
      IsZero F := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map_isZero h⟩
  have := isIso_of_isIso_representedZariskiModulePullback_map B S hS U hF hF (0 : F ⟶ F)
    ⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : F ⟶ F), zero_comp]

/-- A quasi-coherent cohomology sheaf `H^j(K)` is zero if and only if `H^j(Lε^*K)` is. -/
theorem isZero_homology_representedZariskiDerivedPullback_obj_iff
    (K : RepresentedZariskiDerived U) (j : ℤ)
    (hK : ((DerivedCategory.homologyFunctor _ j).obj K).IsQuasicoherent) :
    IsZero ((DerivedCategory.homologyFunctor _ j).obj
      ((representedZariskiDerivedPullback B S hS U).obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ j).obj K) :=
  ((representedZariskiDerivedPullbackHomologyIso B S hS U j).app K).isZero_iff.trans
    (isZero_representedZariskiModulePullback_obj_iff hK)

/-- An object `K` of `D(𝒪_{U_0})` with quasi-coherent cohomology sheaves is bounded if and only if
`Lε^*K` is. -/
theorem isBounded_representedZariskiDerivedPullback_obj_iff (K : RepresentedZariskiDerived U)
    (hK : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj K).IsQuasicoherent) :
    DerivedCategoryB.IsBounded ((representedZariskiDerivedPullback B S hS U).obj K) ↔
      DerivedCategoryB.IsBounded K :=
  and_congr
    (exists_congr fun _ ↦ forall₂_congr fun j _ ↦
      isZero_homology_representedZariskiDerivedPullback_obj_iff K j (hK j))
    (exists_congr fun _ ↦ forall₂_congr fun j _ ↦
      isZero_homology_representedZariskiDerivedPullback_obj_iff K j (hK j))

/-- The object `E ⊗^L Lg_0^*N` of `D(𝒪_{V_0})` for the morphism of schemes `g_0 : V_0 ⟶ U_0`
underlying `g`, in the terms used for morphisms of schemes.  An abbreviation, so that the
lemmas on the functors it is composed of apply. -/
abbrev representedZariskiTensorPullback (E : RepresentedZariskiDerived V)
    (N : RepresentedZariskiDerived U) : RepresentedZariskiDerived V :=
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
    (representedSchemeRepresentedZariskiRingedToposHom B S hS V).toRingedSpace.sheaf).obj E).obj
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom).obj N)

/-- The objects `E ⊗^L Lg_0^*N` formed for the Zariski ringed topoi and for the ringed spaces
agree. -/
def representedZariskiTensorPullbackIso (E : RepresentedZariskiDerived V)
    (N : RepresentedZariskiDerived U) :
    ((representedZariskiDerivedTensor V).obj E).obj
        ((representedZariskiToposDerivedPullback g).obj N) ≅
      representedZariskiTensorPullback g E N :=
  ((representedZariskiDerivedTensor V).obj E).mapIso
      ((Scheme.Hom.zariskiDerivedPullbackIso ((BigFppfOver.toScheme B S hS).map g)).app N) ≪≫
    ((DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso
      (representedSchemeRepresentedZariskiRingedToposHom B S hS V).zariskiRingedSite).app E).app _

/-- If `E` and `N` have quasi-coherent cohomology sheaves, then so has `E ⊗^L Lg_0^*N`
(Stacks 08DW (1) and 08DX (1)). -/
theorem isQuasicoherent_homology_representedZariskiTensorPullback
    (E : RepresentedZariskiDerived V) (N : RepresentedZariskiDerived U)
    (hE : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj E).IsQuasicoherent)
    (hN : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj N).IsQuasicoherent) (j : ℤ) :
    ((DerivedCategory.homologyFunctor _ j).obj
      (representedZariskiTensorPullback g E N)).IsQuasicoherent :=
  DCAG.Duality.isQuasicoherent_homology_derivedTensor_anyModel _ E _ hE
    (DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel _ N hN) j

/-- Let `g : V ⟶ U` be a morphism of schemes of the site, `E ∈ D_qc(V_0)` and `N ∈ D_qc(U_0)`.  The
object `E ⊗^L Lg_0^*N` on the Zariski site of `V` is bounded if and only if `Lε^*E ⊗^L Lg^*Lε^*N` on
the small étale site of `V` is. -/
theorem isBounded_representedZariskiTensorPullback_iff (E : RepresentedZariskiDerived V)
    (N : RepresentedZariskiDerived U)
    (hE : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj E).IsQuasicoherent)
    (hN : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj N).IsQuasicoherent) :
    DerivedCategoryB.IsBounded (representedZariskiTensorPullback g E N) ↔
    DerivedCategoryB.IsBounded
      (((smallEtaleDerivedTensor B S hS (representedSpace V)).obj
        ((representedZariskiDerivedPullback B S hS V).obj E)).obj
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj
            ((representedZariskiDerivedPullback B S hS U).obj N))) := by
  refine (isBounded_representedZariskiDerivedPullback_obj_iff _
    (isQuasicoherent_homology_representedZariskiTensorPullback g E N hE hN)).symm.trans ?_
  let e := (representedZariskiDerivedPullback B S hS V).mapIso
      (representedZariskiTensorPullbackIso g E N).symm ≪≫
    representedZariskiDerivedPullbackTensorPullbackIso g E N
  exact ⟨DerivedCategoryB.isBounded_of_iso e, DerivedCategoryB.isBounded_of_iso e.symm⟩

end AlgebraicGeometry.Space
