/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStalkColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules

/-!
# The stalks of the pullback of a sheaf of modules on a scheme

Let `f : X ⟶ Y` be a morphism of schemes and `x` a point of `X`.

## Main definitions

* `DCAG.ModuleSkyscraper.modulesStalkFunctor`: the stalk at `x` of a sheaf of modules, as an
  `𝒪_{X,x}`-module.
* `DCAG.ModuleSkyscraper.skyModulesFunctor`: the skyscraper sheaf at `x`.
* `DCAG.ModuleSkyscraper.modulesStalkSkyAdjunction`: the stalk is left adjoint to the skyscraper
  sheaf.
* `DCAG.ModuleSkyscraper.pushSkyIso`: the pushforward of a skyscraper sheaf is a skyscraper sheaf.
* `DCAG.ModuleSkyscraper.pullbackStalkIso`: `(f^* N)_x ≅ 𝒪_{X,x} ⊗ N_{f(x)}`, natural in `N`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.ModuleSkyscraper

section Core
variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}

/-- A presheaf of commutative rings, as a presheaf of rings. It is an abbreviation, so that it has
the instances of the composition. -/
abbrev ringCat (R : X.Presheaf CommRingCat.{u}) : X.Presheaf RingCat.{u} :=
  R ⋙ forget₂ CommRingCat.{u} RingCat.{u}

/-- The stalk at `x` of a presheaf of `R`-modules, as an `R_x`-module. It is an abbreviation, so
that its elements are those of the stalk. -/
noncomputable abbrev stalkObj (M : PresheafOfModules.{u} (ringCat R)) (x : X) :
    ModuleCat.{u} ↑(R.stalk x) :=
  ModuleCat.of _ ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)

variable {M N : PresheafOfModules.{u} (ringCat R)}

/-- The linear map `M_x ⟶ N_x` given by a morphism of presheaves of modules. -/
noncomputable def stalkMapLinear (φ : M ⟶ N) (x : X) :
    ↑(TopCat.Presheaf.stalk M.presheaf x) →ₗ[↑(R.stalk x)]
      ↑(TopCat.Presheaf.stalk N.presheaf x) :=
  DCAG.Modules.stalkLinearMap φ

/-- The map on stalks given by `φ` sends the germ of `m` to that of `φ m`. -/
@[simp] lemma stalkMapLinear_germ (φ : M ⟶ N) (x : X) (U : Opens X) (hx : x ∈ U)
    (m : ↑(M.obj (op U))) :
    stalkMapLinear φ x ((TopCat.Presheaf.germ M.presheaf U x hx).hom m)
      = (TopCat.Presheaf.germ N.presheaf U x hx).hom ((φ.app (op U)).hom m) :=
  DCAG.Modules.stalkLinearMap_germ φ U hx m

end Core

section Adjunction

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}} {x : X}
  {M : PresheafOfModules.{u} (ringCat R)} {A : ModuleCat.{u} (R.stalk x)}

/-- The linear map `M_x ⟶ A` given by a morphism from `M` to the skyscraper presheaf of `A`. -/
noncomputable def fromStalkLinear (β : M ⟶ DCAG.Modules.skyscraperPresheaf R x A) :
    stalkObj M x ⟶ A :=
  ModuleCat.ofHom (DCAG.Modules.stalkMapOfSkyscraperPresheafHom R x A M β)

/-- The linear map given by `β` sends the germ of `m` to the value of `β m`. -/
@[simp] lemma fromStalkLinear_germ (β : M ⟶ DCAG.Modules.skyscraperPresheaf R x A) (U : Opens X)
    (hx : x ∈ U) (m : ↑(M.obj (op U))) :
    (fromStalkLinear β).hom ((TopCat.Presheaf.germ M.presheaf U x hx).hom m)
      = (β.app (op U)).hom m ⟨hx⟩ :=
  DCAG.Modules.stalkMapOfSkyscraperPresheafHom_germ R x A M β U hx m

/-- Linear maps `M_x ⟶ A` are morphisms from `M` to the skyscraper presheaf of `A`. -/
noncomputable def homEquivSky (M : PresheafOfModules.{u} (ringCat R))
    (A : ModuleCat.{u} (R.stalk x)) :
    (stalkObj M x ⟶ A) ≃ (M ⟶ DCAG.Modules.skyscraperPresheaf R x A) :=
  (ModuleCat.homEquiv (M := stalkObj M x) (N := A)).trans
    (DCAG.Modules.skyscraperPresheafHomEquiv R x A M).symm

/-- The linear map given by `f ≫ g` is the composition of the map on stalks given by `f` and the
linear map given by `g`. -/
lemma fromStalkLinear_comp {M' : PresheafOfModules.{u} (ringCat R)} (f : M' ⟶ M)
    (g : M ⟶ DCAG.Modules.skyscraperPresheaf R x A) :
    fromStalkLinear (f ≫ g)
      = ModuleCat.ofHom (stalkMapLinear f x) ≫ fromStalkLinear g := by
  ext m
  obtain ⟨U, hU, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq M'.presheaf m
  subst hm
  exact (fromStalkLinear_germ (f ≫ g) U hU m₀).trans
    (((congrArg (fromStalkLinear g).hom (stalkMapLinear_germ f x U hU m₀)).trans
      (fromStalkLinear_germ g U hU ((f.app (op U)).hom m₀))).symm)

end Adjunction

section Scheme

open AlgebraicGeometry

variable (X : Scheme.{u}) (x : X)

/-- The skyscraper sheaf of `A` at `x`, a sheaf of modules on the scheme `X`. -/
noncomputable def skyModules (A : ModuleCat.{u} (X.presheaf.stalk x)) : X.Modules :=
  ⟨DCAG.Modules.skyscraperPresheaf X.presheaf x A,
    DCAG.Modules.skyscraperAbPresheaf_isSheaf x (AddCommGrpCat.of A)⟩

/-- The functor that sends an `𝒪_{X,x}`-module to its skyscraper sheaf at `x`. -/
noncomputable def skyModulesFunctor :
    ModuleCat.{u} ↑(X.presheaf.stalk x) ⥤ X.Modules where
  obj A := skyModules X x A
  map φ := ⟨(DCAG.Modules.skyscraperPresheafFunctor X.presheaf x).map φ⟩
  map_id _A := rfl
  map_comp _φ _ψ := rfl

/-- The functor that sends a sheaf of modules on `X` to its stalk at `x`, an `𝒪_{X,x}`-module. -/
noncomputable def modulesStalkFunctor :
    X.Modules ⥤ ModuleCat.{u} ↑(X.presheaf.stalk x) :=
  SheafOfModules.forget X.ringCatSheaf ⋙ DCAG.Modules.stalkPresheafFunctor X.presheaf x

/-- The stalk at `x` is left adjoint to the skyscraper sheaf at `x`. -/
noncomputable def modulesStalkSkyAdjunction :
    modulesStalkFunctor X x ⊣ skyModulesFunctor X x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M A ↦ (homEquivSky M.val A).trans
        { toFun := fun β ↦ ⟨β⟩
          invFun := fun β ↦ β.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun f g ↦
        fromStalkLinear_comp (x := x) f.val g.val
      homEquiv_naturality_right := fun _f _g ↦ rfl }

/-- The stalk at `x` has a right adjoint. -/
instance isLeftAdjoint_modulesStalkFunctor : (modulesStalkFunctor X x).IsLeftAdjoint :=
  (modulesStalkSkyAdjunction X x).isLeftAdjoint

/-- The skyscraper sheaf at `x` has a left adjoint. -/
instance isRightAdjoint_skyModulesFunctor : (skyModulesFunctor X x).IsRightAdjoint :=
  (modulesStalkSkyAdjunction X x).isRightAdjoint

end Scheme

section Pullback

open AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- The morphism of abelian presheaves from the pushforward of the skyscraper sheaf of `A` at `x` to
the skyscraper sheaf at `f(x)`. -/
noncomputable def pushSkyAbHom (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    ((Scheme.Modules.pushforward f).obj (skyModules X x A)).val.presheaf ⟶
      (skyModules Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj A)).val.presheaf where
  app V := AddCommGrpCat.ofHom
    { toFun := fun g p ↦ g ⟨p.down⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- The morphism from the pushforward of the skyscraper sheaf of `A` at `x` to the skyscraper sheaf
at `f(x)`. -/
noncomputable def pushSkyHom (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    (Scheme.Modules.pushforward f).obj (skyModules X x A) ⟶
      skyModules Y (f x) ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj A) :=
  ⟨PresheafOfModules.homMk (pushSkyAbHom f x A) (fun V r g ↦ funext fun p ↦ by
    change (X.presheaf.germ ((Opens.map f.base).obj V.unop) x p.down).hom
        ((f.app V.unop).hom r) • g ⟨p.down⟩
      = (f.stalkMap x).hom ((Y.presheaf.germ V.unop (f x) p.down).hom r) • g ⟨p.down⟩
    rw [Scheme.Hom.germ_stalkMap_apply f V.unop x p.down r])⟩

/-- The morphism of abelian presheaves from the skyscraper sheaf at `f(x)` to the pushforward of the
skyscraper sheaf at `x`. -/
noncomputable def pushSkyAbInv (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    (skyModules Y (f x)
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj A)).val.presheaf ⟶
      ((Scheme.Modules.pushforward f).obj (skyModules X x A)).val.presheaf where
  app V := AddCommGrpCat.ofHom
    { toFun := fun g p ↦ g ⟨p.down⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- The morphism from the skyscraper sheaf at `f(x)` to the pushforward of the skyscraper sheaf at
`x`. -/
noncomputable def pushSkyInv (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    skyModules Y (f x) ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj A) ⟶
      (Scheme.Modules.pushforward f).obj (skyModules X x A) :=
  ⟨PresheafOfModules.homMk (pushSkyAbInv f x A) (fun V r g ↦ funext fun p ↦ by
    change (f.stalkMap x).hom ((Y.presheaf.germ V.unop (f x) p.down).hom r) • g ⟨p.down⟩
      = (X.presheaf.germ ((Opens.map f.base).obj V.unop) x p.down).hom
          ((f.app V.unop).hom r) • g ⟨p.down⟩
    rw [Scheme.Hom.germ_stalkMap_apply f V.unop x p.down r])⟩

/-- The pushforward of the skyscraper sheaf of `A` at `x` is the skyscraper sheaf of `A` at `f(x)`.
-/
noncomputable def pushSkyObjIso (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    (Scheme.Modules.pushforward f).obj (skyModules X x A) ≅
      skyModules Y (f x) ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj A) where
  hom := pushSkyHom f x A
  inv := pushSkyInv f x A
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The pushforward of skyscraper sheaves at `x` is the skyscraper sheaf at `f(x)`, as an
isomorphism of functors. -/
noncomputable def pushSkyIso :
    skyModulesFunctor X x ⋙ Scheme.Modules.pushforward f ≅
      ModuleCat.restrictScalars (f.stalkMap x).hom ⋙ skyModulesFunctor Y (f x) :=
  NatIso.ofComponents (pushSkyObjIso f x) (fun _ ↦ rfl)

/-- The isomorphism `𝒪_{X,x} ⊗ N_{f(x)} ≅ (f^* N)_x`, natural in `N`. -/
@[stacks 0098 "for `Scheme.Modules.pullback`"]
noncomputable def pullbackStalkIso :
    modulesStalkFunctor Y (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom ≅
      Scheme.Modules.pullback f ⋙ modulesStalkFunctor X x :=
  (conjugateIsoEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (modulesStalkSkyAdjunction X x))
    ((modulesStalkSkyAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))).symm (pushSkyIso f x)

/-- The isomorphism `𝒪_{X,x} ⊗ N_{f(x)} ≅ (f^* N)_x` of `𝒪_{X,x}`-modules. -/
noncomputable def pullbackStalkObjIso (N : Y.Modules) :
    (ModuleCat.extendScalars (f.stalkMap x).hom).obj (stalkObj N.val (f x))
      ≅ stalkObj ((Scheme.Modules.pullback f).obj N).val x :=
  (pullbackStalkIso f x).app N

/-- The isomorphism `𝒪_{X,x} ⊗ N_{f(x)} ≅ (f^* N)_x`, as a linear equivalence. -/
noncomputable def pullbackStalkLinearEquiv (N : Y.Modules) :=
  (pullbackStalkObjIso f x N).toLinearEquiv

end Pullback

end DCAG.ModuleSkyscraper
