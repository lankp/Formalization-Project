/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionsColimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The inverse image of a quasi-coherent module on an affine scheme

Let `φ : R ⟶ T` be a morphism of commutative rings.

## Main definitions

* `DCAG.AlgebraicGeometry.SectionsColimit.tildePullbackIso`: the inverse image of `M^~` along
  `Spec φ` is `(T ⊗_R M)^~`.
* `DCAG.AlgebraicGeometry.SectionsColimit.sectionsPullbackIso`: the global sections of the inverse
  image of a quasi-coherent module `F` are `T ⊗_R Γ(F, ⊤)`.

## Main results

* `DCAG.AlgebraicGeometry.SectionsColimit.isQuasicoherent_pullback_specMap`: the inverse image of a
  quasi-coherent module along `Spec φ` is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.SectionsColimit

/-- A section `r` of `𝒪_Y` acts on the sections of a direct image through `f.app U`. -/
theorem pushforward_app_smul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : X.Modules) (U : Y.Opens) (r : Γ(Y, U)) (x : Γ(N, f ⁻¹ᵁ U)) :
    (f.app U r) • x = (r • (show Γ((Scheme.Modules.pushforward f).obj N, U) from x)) := rfl

/-- An element of `R` acts on the global sections of a sheaf of modules on `Spec R` through
`R ≅ Γ(Spec R, ⊤)`. -/
theorem moduleSpecΓ_smul {R : CommRingCat.{u}} (M : (Spec R).Modules) (r : R) (x : Γ(M, ⊤)) :
    ((Scheme.ΓSpecIso R).inv.hom r) • x = (r • (show (moduleSpecΓFunctor.obj M) from x)) := rfl

variable {R T : CommRingCat.{u}} (φ : R ⟶ T)

/-! ### The comparison of the two right adjoints -/

/-- The `R`-module of global sections of the direct image along `Spec φ`. -/
def pullbackSections : (Spec T).Modules ⥤ ModuleCat R :=
  Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor

/-- The `T`-module of global sections, with scalars restricted along `φ`. -/
def sectionsRestrictScalars : (Spec T).Modules ⥤ ModuleCat R :=
  moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom

/-- The identity of `Γ(N, ⊤)` as an `R`-linear equivalence between the sections of the direct image
and the sections with restricted scalars. -/
def pullbackSectionsEquiv (N : (Spec T).Modules) :
    ((pullbackSections φ).obj N) ≃ₗ[R] ((sectionsRestrictScalars φ).obj N) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    change ((Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv.hom r)) • (show Γ(N, ⊤) from x)
      = ((Scheme.ΓSpecIso T).inv.hom (φ.hom r)) • (show Γ(N, ⊤) from x)
    rw [elementwise_of% (Scheme.ΓSpecIso_inv_naturality φ)]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The global sections of the direct image along `Spec φ` are the global sections with scalars
restricted along `φ`. -/
def pullbackSectionsIso : pullbackSections φ ≅ sectionsRestrictScalars φ :=
  NatIso.ofComponents (fun N ↦ (pullbackSectionsEquiv φ N).toModuleIso) (fun _ ↦ rfl)

/-! ### Base change for the pullback of a quasi-coherent module -/

/-- `M ↦ (Spec φ)^* M^~` is left adjoint to the global sections of the direct image. -/
def tildePullbackAdjunction :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣ pullbackSections φ :=
  tilde.adjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))

/-- `M ↦ (T ⊗_R M)^~` is left adjoint to the global sections of the direct image. -/
def extendScalarsTildeAdjunction :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor T ⊣ pullbackSections φ :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction).ofNatIsoRight
    (pullbackSectionsIso φ).symm

/-- The inverse image of `M^~` along `Spec φ` is `(T ⊗_R M)^~`, naturally in `M`. -/
def tildePullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor T :=
  (tildePullbackAdjunction φ).leftAdjointUniq (extendScalarsTildeAdjunction φ)

/-- The global sections of the inverse image of `M^~` along `Spec φ` are `T ⊗_R M`. -/
def tildeSectionsPullbackIso (M : ModuleCat R) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map φ)).obj ((tilde.functor R).obj M))
      ≅ (ModuleCat.extendScalars φ.hom).obj M :=
  moduleSpecΓFunctor.mapIso ((tildePullbackIso φ).app M) ≪≫
    (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).symm

/-- The global sections of the inverse image of a quasi-coherent module `F` along `Spec φ` are
`T ⊗_R Γ(F, ⊤)`. -/
def sectionsPullbackIso (F : (Spec R).Modules) [F.IsQuasicoherent] :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map φ)).obj F)
      ≅ (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj F) :=
  moduleSpecΓFunctor.mapIso ((Scheme.Modules.pullback (Spec.map φ)).mapIso
    (asIso (Scheme.Modules.fromTildeΓ F)).symm) ≪≫
    tildeSectionsPullbackIso φ _

/-- The inverse image of a quasi-coherent module along `Spec φ` is quasi-coherent. -/
instance isQuasicoherent_pullback_specMap (F : (Spec R).Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pullback (Spec.map φ)).obj F).IsQuasicoherent := by
  have e : (Scheme.Modules.pullback (Spec.map φ)).obj F ≅
      (tilde.functor T).obj ((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj F)) :=
    (Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso (Scheme.Modules.fromTildeΓ F)).symm ≪≫
      (tildePullbackIso φ).app _
  exact (SheafOfModules.isQuasicoherent (Spec T).ringCatSheaf).prop_of_iso e.symm inferInstance

end DCAG.AlgebraicGeometry.SectionsColimit
