/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedModuleSingle
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SchemeModule.Defs

/-!
# Modules of a scheme on an algebraic space that maps to it

Let `c : X ⟶ W` be a morphism from an algebraic space to a scheme of the site, `w : W ⟶ V` a
morphism of schemes and `M` an invertible module on `V`. The inverse image of `M` on `X`, in degree
zero, is compatible with tensor products and with inverse images. This is used for `c` and `w`
isomorphisms, when it carries modules on a fibre product of schemes to the fibre product of the
algebraic spaces that they represent.

## Main definitions

In
`AlgebraicSpace/DerivedCategoriesOfSpaces/SchemeModule/Defs.lean`:

* `DCAG.AlgebraicSpace.schemeModule`: the inverse image of `M` on `X`, in degree zero.

## Main results

* `DCAG.AlgebraicSpace.nonempty_schemeModule_tensor_iso`: tensor products.
* `DCAG.AlgebraicSpace.nonempty_schemeModule_pullback_iso`: the module `r^*L` for
  `r : V ⟶ T`.
* `DCAG.AlgebraicSpace.nonempty_pull_schemeModule_iso`: inverse images along `Y ⟶ X`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01CD.

## Tags

invertible sheaf, algebraic space, derived pullback
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space RingedSpaceModuleAdjunction

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {W : BigFppfOver B S hS} (c : X ⟶ schemeSpace W)
  {V : Scheme.{u}} (w : (BigFppfOver.toScheme B S hS).obj W ⟶ V)

/-- The inverse image on `X` of a module `M` on `V` is `Lc^*` of the complex associated with
`w^*M`. -/
theorem schemeModule_eq (M : SheafOfModules.{u} (structureSheafRing V.toRingedSpace)) :
    schemeModule c w M =
      (pull c).obj (representedModuleSingle W ((modulePullback w.toLRSHom.toShHom).obj M)) :=
  rfl

/-- Isomorphic modules on a scheme have isomorphic associated complexes. -/
def representedModuleSingleMapIso (T : BigFppfOver B S hS)
    {L N : SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)} (e : L ≅ N) :
    representedModuleSingle T L ≅ representedModuleSingle T N :=
  (DerivedCategory.singleFunctor _ 0).mapIso
    ((representedAssociatedModule B S hS T (schemeSpace T).property).mapIso e)

/-- Isomorphic modules have isomorphic inverse images. -/
def schemeModuleMapIso {M N : SheafOfModules.{u} (structureSheafRing V.toRingedSpace)}
    (e : M ≅ N) : schemeModule c w M ≅ schemeModule c w N :=
  (pull c).mapIso (representedModuleSingleMapIso W ((modulePullback w.toLRSHom.toShHom).mapIso e))

/-- The inverse image of modules along a morphism of schemes commutes with tensor products (Stacks,
Tag 01CD). -/
def modulePullbackSchemeTensorIso {U : Scheme.{u}} (f : U ⟶ V)
    (M N : SheafOfModules.{u} (structureSheafRing V.toRingedSpace)) :
    (modulePullback f.toLRSHom.toShHom).obj (DCAG.SheafOfModules.schemeTensor V M N) ≅
      DCAG.SheafOfModules.schemeTensor U ((modulePullback f.toLRSHom.toShHom).obj M)
        ((modulePullback f.toLRSHom.toShHom).obj N) :=
  (DCAG.RingedSpace.comparisonBifunctorIso f.toLRSHom.toShHom).app (M, N)

/-- The inverse image of modules along a composite of morphisms of schemes. -/
def modulePullbackSchemeCompIso {U T : Scheme.{u}} {f : U ⟶ V} {g : V ⟶ T} {h : U ⟶ T}
    (hfg : f ≫ g = h) (L : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    (modulePullback f.toLRSHom.toShHom).obj ((modulePullback g.toLRSHom.toShHom).obj L) ≅
      (modulePullback h.toLRSHom.toShHom).obj L :=
  ((modulePullbackComp f.toLRSHom.toShHom g.toLRSHom.toShHom).app L).symm ≪≫
    (eqToIso (congrArg (fun k : U ⟶ T ↦ modulePullback k.toLRSHom.toShHom) hfg)).app L

/-- The inverse image of `M ⊗ N`, for `N` invertible, is the derived tensor product. -/
theorem nonempty_schemeModule_tensor_iso
    (M N : SheafOfModules.{u} (structureSheafRing V.toRingedSpace))
    (hN : DCAG.SheafOfModules.IsInvertible V.presheaf V.ringCatIsSheaf N) :
    Nonempty (schemeModule c w (DCAG.SheafOfModules.schemeTensor V M N) ≅
      tensorObj (schemeModule c w M) (schemeModule c w N)) :=
  have := hN
  ⟨(pull c).mapIso (representedModuleSingleMapIso W (modulePullbackSchemeTensorIso w M N)) ≪≫
    (pull c).mapIso (representedModuleSingleTensorIso W _ _
      (DCAG.RingedSpace.modulePullback_isInvertible w.toLRSHom.toShHom N)) ≪≫
    AlgebraicSpace.pullTensorIso c _ _⟩

/-- The inverse image on `X` of the module `r^*L`, for an invertible module `L` on `T` and
`r : V ⟶ T`, is the inverse image of `L` under the morphism `X ⟶ T` of algebraic spaces. -/
theorem nonempty_schemeModule_pullback_iso {T : BigFppfOver B S hS} (g : W ⟶ T)
    (r : V ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (h : w ≫ r = (BigFppfOver.toScheme B S hS).map g) {p : X ⟶ schemeSpace T}
    (hp : c ≫ schemeSpaceMap g = p)
    (L : SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      ((BigFppfOver.toScheme B S hS).obj T).ringCatIsSheaf L) :
    Nonempty (schemeModule c w ((modulePullback r.toLRSHom.toShHom).obj L) ≅
      (pull p).obj (representedModuleSingle T L)) := by
  subst hp
  exact ⟨(pull c).mapIso (representedModuleSingleMapIso W (modulePullbackSchemeCompIso h L) ≪≫
      (representedModuleSinglePullbackIso g L hL).symm) ≪≫
    ((BaseChange.pullComp B S hS c (schemeSpaceMap g)).app _).symm⟩

/-- The derived inverse image of `schemeModule c w M` along a morphism `h : T' ⟶ X` from a scheme of
the site is the module associated with the inverse image of the invertible module `M` along the
morphism of schemes `T' ⟶ W ⟶ V`. -/
theorem nonempty_pull_schemeModule_iso {T' : BigFppfOver B S hS} (h : schemeSpace T' ⟶ X)
    (g : T' ⟶ W) (hg : h ≫ c = schemeSpaceMap g)
    {t : (BigFppfOver.toScheme B S hS).obj T' ⟶ V}
    (ht : (BigFppfOver.toScheme B S hS).map g ≫ w = t)
    (M : SheafOfModules.{u} (structureSheafRing V.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible V.presheaf V.ringCatIsSheaf M) :
    Nonempty ((pull h).obj (schemeModule c w M) ≅
      representedModuleSingle T' ((modulePullback t.toLRSHom.toShHom).obj M)) := by
  have := hM
  exact ⟨((BaseChange.pullComp B S hS h c).app _).symm ≪≫
    (eqToIso (congrArg pull hg)).app _ ≪≫
    representedModuleSinglePullbackIso g _
      (DCAG.RingedSpace.modulePullback_isInvertible w.toLRSHom.toShHom M) ≪≫
    representedModuleSingleMapIso T'
      (modulePullbackSchemeCompIso ht M)⟩

end DCAG.AlgebraicSpace
