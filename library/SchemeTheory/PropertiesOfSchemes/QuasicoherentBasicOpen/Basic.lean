/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasicoherentBasicOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Sections of a quasi-coherent module over a basic open

For a quasi-coherent module `F` on a scheme `X`, an affine open `U` and a function `g` on `U`, the
restriction `Γ(F, U) ⟶ Γ(F, X.basicOpen g)` is the localization at the powers of `g` ([Stacks, Tag
01P7]).

## Main definitions

* `AlgebraicGeometry.sectionsLinearEquivOfIso`: the linear equivalence on sections of an isomorphism
  of modules.
* `AlgebraicGeometry.basicOpenSectionsBaseChangeIso`: the sections over a basic open as a base
  change of those over `U`.

## Main results

* `AlgebraicGeometry.isLocalizedModule_restrict_basicOpen`: the statement above.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TensorProduct
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- An isomorphism of modules on a scheme gives a linear equivalence on the sections over an open.
-/
noncomputable def sectionsLinearEquivOfIso {M N : X.Modules} (e : M ≅ N) (V : X.Opens) :
    Γ(M, V) ≃ₗ[Γ(X, V)] Γ(N, V) where
  toFun a := Scheme.Modules.Hom.app e.hom V a
  map_add' a b := map_add _ a b
  map_smul' r a := Scheme.Modules.Hom.app_smul e.hom r a
  invFun a := Scheme.Modules.Hom.app e.inv V a
  left_inv a := by
    have h : Scheme.Modules.Hom.app e.hom V ≫ Scheme.Modules.Hom.app e.inv V = 𝟙 _ := by
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
    calc Scheme.Modules.Hom.app e.inv V (Scheme.Modules.Hom.app e.hom V a)
        = (Scheme.Modules.Hom.app e.hom V ≫ Scheme.Modules.Hom.app e.inv V) a :=
          (ConcreteCategory.comp_apply _ _ a).symm
      _ = a := by rw [h]; rfl
  right_inv a := by
    have h : Scheme.Modules.Hom.app e.inv V ≫ Scheme.Modules.Hom.app e.hom V = 𝟙 _ := by
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
    calc Scheme.Modules.Hom.app e.hom V (Scheme.Modules.Hom.app e.inv V a)
        = (Scheme.Modules.Hom.app e.inv V ≫ Scheme.Modules.Hom.app e.hom V) a :=
          (ConcreteCategory.comp_apply _ _ a).symm
      _ = a := by rw [h]; rfl

/-- The equivalence `sectionsLinearEquivOfIso e V` is `e.hom` on sections over `V`. -/
@[simp]
theorem sectionsLinearEquivOfIso_apply {M N : X.Modules} (e : M ≅ N) (V : X.Opens)
    (a : Γ(M, V)) :
    sectionsLinearEquivOfIso e V a = Scheme.Modules.Hom.app e.hom V a := rfl

/-- The pullback of a module along the identity is isomorphic to the module. -/
noncomputable def pullbackIdIso (F : X.Modules) :
    (Scheme.Modules.pullback (𝟙 X)).obj F ≅ F :=
  ((Scheme.Modules.restrictFunctorIsoPullback (𝟙 X)).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorId (X := X)).app F

/-- The sections of the pullback of a module along the identity are those of the module. -/
noncomputable def pullbackIdSectionsEquiv (F : X.Modules) (V : X.Opens) :
    Γ((Scheme.Modules.pullback (𝟙 X)).obj F, V) ≃ₗ[Γ(X, V)] Γ(F, V) :=
  sectionsLinearEquivOfIso (pullbackIdIso F) V

/-- The equivalence `pullbackIdSectionsEquiv` takes the pullback of a section to its restriction. -/
theorem pullbackIdSectionsEquiv_pullbackSection (F : X.Modules) (U V : X.Opens)
    (h : V ≤ (𝟙 X) ⁻¹ᵁ U) (h' : V ≤ U) (a : Γ(F, U)) :
    pullbackIdSectionsEquiv F V (Scheme.Modules.pullbackSection (𝟙 X) F U V h a) =
      F.presheaf.map (homOfLE h').op a := by
  have hIm : (𝟙 X) ''ᵁ V ≤ U := by simpa using h'
  have hVeq : V = (𝟙 X) ''ᵁ V := by simp
  have h₁ := Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection (𝟙 X) F U V h hIm a
  have hcomp : F.presheaf.map (homOfLE hIm).op ≫ F.presheaf.map (eqToHom hVeq).op =
      F.presheaf.map (homOfLE h').op := by
    rw [← Functor.map_comp]
    congr 1
  calc pullbackIdSectionsEquiv F V (Scheme.Modules.pullbackSection (𝟙 X) F U V h a)
      = Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorId (X := X)).hom.app F) V
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.restrictFunctorIsoPullback (𝟙 X)).inv.app F) V
            (Scheme.Modules.pullbackSection (𝟙 X) F U V h a)) := rfl
    _ = Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorId (X := X)).hom.app F) V
          (F.presheaf.map (homOfLE hIm).op a) :=
        congrArg _ h₁
    _ = F.presheaf.map (eqToHom hVeq).op (F.presheaf.map (homOfLE hIm).op a) := rfl
    _ = F.presheaf.map (homOfLE h').op a := by
        rw [← ConcreteCategory.comp_apply, hcomp]

/-- An isomorphism of modules on a scheme gives an isomorphism of the modules of sections over an
open. -/
noncomputable def sectionsModuleIsoOfIso {M N : X.Modules} (e : M ≅ N) (V : X.Opens) :
    ModuleCat.of Γ(X, V) Γ(M, V) ≅ ModuleCat.of Γ(X, V) Γ(N, V) :=
  (sectionsLinearEquivOfIso e V).toModuleIso

variable (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))

/-- The basic open of a function on `U` is contained in the preimage of `U` under the identity. -/
theorem basicOpen_le_id_preimage : X.basicOpen g ≤ (𝟙 X) ⁻¹ᵁ U := by
  simpa using X.basicOpen_le g

/-- The sections of a quasi-coherent module over a basic open of an affine open are the base change
of its sections over the affine open. -/
noncomputable def basicOpenSectionsBaseChangeIso :
    (ModuleCat.extendScalars (Scheme.Hom.appLE (𝟙 X) U (X.basicOpen g)
          (basicOpen_le_id_preimage g)).hom).obj (ModuleCat.of Γ(X, U) Γ(F, U)) ≅
      ModuleCat.of Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) :=
  affinePullbackSectionsBaseChangeIso (𝟙 X) F hU (hU.basicOpen g)
      (basicOpen_le_id_preimage g) ≪≫
    sectionsModuleIsoOfIso (pullbackIdIso F) (X.basicOpen g)

/-- The isomorphism `basicOpenSectionsBaseChangeIso` takes `1 ⊗ a` to the restriction of `a`. -/
theorem basicOpenSectionsBaseChangeIso_hom_one_tmul (a : Γ(F, U)) :
    (basicOpenSectionsBaseChangeIso F hU g).hom
        ((1 : Γ(X, X.basicOpen g)) ⊗ₜ[Γ(X, U),
          (Scheme.Hom.appLE (𝟙 X) U (X.basicOpen g) (basicOpen_le_id_preimage g)).hom] a) =
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op a := by
  have h1 := affinePullbackSectionsBaseChangeIso_one_tmul (𝟙 X) F hU (hU.basicOpen g)
    (basicOpen_le_id_preimage g) a
  have h2 := pullbackIdSectionsEquiv_pullbackSection F U (X.basicOpen g)
    (basicOpen_le_id_preimage g) (X.basicOpen_le g) a
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  exact (congrArg
    (fun z ↦ (sectionsModuleIsoOfIso (pullbackIdIso F) (X.basicOpen g)).hom z) h1).trans h2

/-- A map from the sections over `U` to those over a basic open is a base change if it is `a ↦ Φ (1
⊗ a)` for an isomorphism `Φ` from the extension of scalars. -/
private theorem isBaseChange_of_iso {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (g : Γ(X, U)) (h : X.basicOpen g ≤ (𝟙 X) ⁻¹ᵁ U)
    [Module Γ(X, U) Γ(F, X.basicOpen g)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g)]
    (ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ(F, X.basicOpen g))
    (Φ : ((ModuleCat.extendScalars (Scheme.Hom.appLE (𝟙 X) U (X.basicOpen g) h).hom).obj
        (ModuleCat.of Γ(X, U) Γ(F, U))) ≅
      ModuleCat.of Γ(X, X.basicOpen g) Γ(F, X.basicOpen g))
    (hΦ : ∀ a, Φ.hom ((1 : Γ(X, X.basicOpen g)) ⊗ₜ[Γ(X, U),
        (Scheme.Hom.appLE (𝟙 X) U (X.basicOpen g) h).hom] a) = ρ a) :
    IsBaseChange Γ(X, X.basicOpen g) ρ :=
  IsBaseChange.of_equiv Φ.toLinearEquiv fun a ↦
    (Iso.toLinearEquiv_apply Φ _).trans (hΦ a)

include hU in
/-- For a quasi-coherent module and an affine open `U`, the restriction of sections to the basic
open of a function `g` on `U` is the localization at the powers of `g`. -/
theorem isLocalizedModule_restrict_basicOpen
    [Module Γ(X, U) Γ(F, X.basicOpen g)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g)]
    (ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ(F, X.basicOpen g))
    (hρ : ∀ a, ρ a = F.presheaf.map (homOfLE (X.basicOpen_le g)).op a) :
    IsLocalizedModule (Submonoid.powers g) ρ := by
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers g) Γ(X, X.basicOpen g)]
  exact isBaseChange_of_iso F g (basicOpen_le_id_preimage g) ρ
    (basicOpenSectionsBaseChangeIso F hU g)
    fun a ↦ (basicOpenSectionsBaseChangeIso_hom_one_tmul F hU g a).trans (hρ a).symm

end AlgebraicGeometry
