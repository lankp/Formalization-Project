/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Mathlib
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Base change for direct images of quasi-coherent modules on affine schemes

Let
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
be the square of spectra of a pushout square of commutative rings. The base-change morphism
$g^* f_* M \to f'_* g'^* M$ is an isomorphism for every quasi-coherent module $M$ on $X$.

## Main results

* `DCAG.AlgebraicGeometry.ModuleBaseChange.isIso_baseChangeNatTrans_specMap`: this statement.
* `DCAG.AlgebraicGeometry.ModuleBaseChange.baseChangeNatTrans_unit_top`: for every commutative
  square of schemes, the base-change morphism maps the pullback of a global section to its pullback.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ModuleBaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The base-change morphism is compatible with the units of the adjunctions $g'^* \dashv g'_*$ and
$g^* \dashv g_*$. -/
lemma unit_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M) ≫
      (AffinePushforward.pushforwardSquareIso w).hom.app
        ((Scheme.Modules.pullback g').obj M) =
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforward g).map
        ((AffinePushforward.baseChangeNatTrans w).app M) :=
  unit_mateEquiv_symm (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (AffinePushforward.pushforwardSquareIso w).hom M

/-- The version of `unit_baseChangeNatTrans` on global sections. -/
lemma baseChangeNatTrans_val_app_top (w : g' ≫ f = f' ≫ g) (M : X.Modules)
    (a : M.val.obj (op (⊤ : X.Opens))) :
    ((AffinePushforward.baseChangeNatTrans w).app M).val.app (op (⊤ : S'.Opens))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            ((Scheme.Modules.pushforward f).obj M)).val.app (op (⊤ : S.Opens)) a) =
      ((AffinePushforward.pushforwardSquareIso w).hom.app
          ((Scheme.Modules.pullback g').obj M)).val.app (op (⊤ : S.Opens))
        (((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M).val.app
          (op (⊤ : X.Opens)) a) :=
  (congrArg (fun t : (Scheme.Modules.pushforward f).obj M ⟶
      (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f').obj
        ((Scheme.Modules.pullback g').obj M)) ↦
      t.val.app (op (⊤ : S.Opens)) a) (unit_baseChangeNatTrans w M)).symm

/-- On global sections, the comparison of the two composite direct images around a commutative
square is the identity. -/
lemma pushforwardSquareIso_val_app_top (w : g' ≫ f = f' ≫ g) (N : X'.Modules)
    (b : N.val.obj (op (⊤ : X'.Opens))) :
    ((AffinePushforward.pushforwardSquareIso w).hom.app N).val.app (op (⊤ : S.Opens)) b = b := by
  have E : (f' ≫ g) ⁻¹ᵁ (⊤ : S.Opens) = (g' ≫ f) ⁻¹ᵁ (⊤ : S.Opens) := by rw [w]
  have h : N.presheaf.map ((eqToHom E).op) = 𝟙 _ :=
    (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans (N.presheaf.map_id _)
  exact ConcreteCategory.congr_hom h b

/-- For a commutative square of schemes, the base-change morphism maps the pullback of a global
section to its pullback. -/
lemma baseChangeNatTrans_unit_top (w : g' ≫ f = f' ≫ g) (M : X.Modules)
    (a : M.val.obj (op (⊤ : X.Opens))) :
    ((AffinePushforward.baseChangeNatTrans w).app M).val.app (op (⊤ : S'.Opens))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            ((Scheme.Modules.pushforward f).obj M)).val.app (op (⊤ : S.Opens)) a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M).val.app
        (op (⊤ : X.Opens)) a :=
  (baseChangeNatTrans_val_app_top w M a).trans
    (pushforwardSquareIso_val_app_top w _ _)

section Affine

open scoped ChangeOfRings

variable {A B₁ B₂ C : CommRingCat.{u}} {φ₁ : A ⟶ B₁} {φ₂ : A ⟶ B₂} {ψ₁ : B₁ ⟶ C} {ψ₂ : B₂ ⟶ C}

/-- A commutative square of commutative rings gives a commutative square of spectra. -/
lemma specSquare (comm : φ₂ ≫ ψ₂ = φ₁ ≫ ψ₁) :
    Spec.map ψ₂ ≫ Spec.map φ₂ = Spec.map ψ₁ ≫ Spec.map φ₁ := by
  rw [← Spec.map_comp, ← Spec.map_comp, comm]

/-- For a commutative square of rings, the base-change morphism sends the section `1 ⊗ a` of
`(Spec φ₁)^* (Spec φ₂)_* M` to the pullback of `a` along `Spec ψ₂`. -/
private lemma map_quasicoherentPullbackSectionsIso_one_tmul (comm : φ₂ ≫ ψ₂ = φ₁ ≫ ψ₁)
    (M : (Spec B₂).Modules) [((Scheme.Modules.pushforward (Spec.map φ₂)).obj M).IsQuasicoherent]
    (a : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ₂)).obj M)) :
    ((quasicoherentPullbackSectionsIso A B₁ φ₁
        ((Scheme.Modules.pushforward (Spec.map φ₂)).obj M)).hom ≫ moduleSpecΓFunctor.map
          ((AffinePushforward.baseChangeNatTrans (specSquare comm)).app M))
        ((1 : B₁) ⊗ₜ[A, φ₁.hom] a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ψ₂)).unit.app M).val.app
        (op ⊤) a :=
  (congrArg (fun z ↦ ((AffinePushforward.baseChangeNatTrans (specSquare comm)).app M).val.app
      (op (⊤ : (Spec B₁).Opens)) z)
        (quasicoherentPullbackSectionsIso_hom_one_tmul A B₁ φ₁ _ a)).trans
    (baseChangeNatTrans_unit_top (specSquare comm) M a)

/-- For a pushout square of rings, a morphism `u : P ⟶ N` over `φ₂`, a morphism `v` from `C ⊗ N` and
a morphism `w`, the composite of `B₁ ⊗ u`, the isomorphism `B₁ ⊗ N ≅ C ⊗ N`, `v` and `w` sends
`1 ⊗ a` to `w (v (1 ⊗ u a))`. -/
private lemma map_pushoutBaseChange_inv_one_tmul (comm : ψ₂.hom.comp φ₂.hom = ψ₁.hom.comp φ₁.hom)
    (hp : MilnorPatching.IsPushoutSquare φ₂.hom φ₁.hom ψ₂.hom ψ₁.hom comm)
    {P : ModuleCat.{u} A} {N : ModuleCat.{u} B₂} {Q : ModuleCat.{u} C} {T : ModuleCat.{u} B₁}
    (u : P ⟶ (ModuleCat.restrictScalars φ₂.hom).obj N)
    (v : (ModuleCat.extendScalars ψ₂.hom).obj N ⟶ Q)
    (w : (ModuleCat.restrictScalars ψ₁.hom).obj Q ⟶ T) (a : P) :
    ((ModuleCat.extendScalars φ₁.hom).map u ≫
        (MilnorPatching.pushoutBaseChange φ₂.hom φ₁.hom ψ₂.hom ψ₁.hom comm hp).inv.app N ≫
        (ModuleCat.restrictScalars ψ₁.hom).map v ≫ w) ((1 : B₁) ⊗ₜ[A, φ₁.hom] a) =
      w (v ((1 : C) ⊗ₜ[B₂, ψ₂.hom] (u a))) := by
  have h := MilnorPatching.pushoutBaseChangeIso_inv_tmul φ₂.hom φ₁.hom ψ₂.hom ψ₁.hom comm hp N 1
    (u a)
  rw [map_one] at h
  exact congrArg (ConcreteCategory.hom ((ModuleCat.restrictScalars ψ₁.hom).map v ≫ w)) h

/-- Let
```
A --φ₁--> B₁
|φ₂       |ψ₁
B₂ --ψ₂-> C
```
be a pushout square of commutative rings and `M` a quasi-coherent module on `Spec B₂`. The
base-change morphism `(Spec φ₁)^* (Spec φ₂)_* M ⟶ (Spec ψ₁)_* (Spec ψ₂)^* M` is an isomorphism. -/
theorem isIso_baseChangeNatTrans_specMap (comm : φ₂ ≫ ψ₂ = φ₁ ≫ ψ₁)
    (hp : MilnorPatching.IsPushoutSquare φ₂.hom φ₁.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, comm]))
    (M : (Spec B₂).Modules) [M.IsQuasicoherent] :
    IsIso ((AffinePushforward.baseChangeNatTrans (specSquare comm)).app M) := by
  have hq1 : ((Scheme.Modules.pushforward (Spec.map φ₂)).obj M).IsQuasicoherent :=
    DCAG.Descent.isQuasicoherent_pushforward_specMap φ₂ M
  have hq2 : ((Scheme.Modules.pullback (Spec.map ψ₂)).obj M).IsQuasicoherent :=
    DCAG.Descent.isQuasicoherent_pullback_specMap ψ₂ M
  have hL : ((Scheme.Modules.pushforward (Spec.map φ₂) ⋙
      Scheme.Modules.pullback (Spec.map φ₁)).obj M).IsQuasicoherent :=
    DCAG.Descent.isQuasicoherent_pullback_specMap φ₁ _
  have hR : ((Scheme.Modules.pullback (Spec.map ψ₂) ⋙
      Scheme.Modules.pushforward (Spec.map ψ₁)).obj M).IsQuasicoherent :=
    DCAG.Descent.isQuasicoherent_pushforward_specMap ψ₁ _
  let u₁ := quasicoherentPullbackSectionsIso A B₁ φ₁
    ((Scheme.Modules.pushforward (Spec.map φ₂)).obj M)
  let u₂ := quasicoherentPullbackSectionsIso B₂ C ψ₂ M
  let u₃ := (DCAG.Descent.pushforwardSpecΓIso ψ₁).app
    ((Scheme.Modules.pullback (Spec.map ψ₂)).obj M)
  let u₄ := (DCAG.Descent.pushforwardSpecΓIso φ₂).app M
  let alg := MilnorPatching.pushoutBaseChange φ₂.hom φ₁.hom ψ₂.hom ψ₁.hom _ hp
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ ?_
  have key : u₁.hom ≫ moduleSpecΓFunctor.map
        ((AffinePushforward.baseChangeNatTrans (specSquare comm)).app M) =
      (ModuleCat.extendScalars φ₁.hom).map u₄.hom ≫
        alg.inv.app (moduleSpecΓFunctor.obj M) ≫
        (ModuleCat.restrictScalars ψ₁.hom).map u₂.hom ≫ u₃.inv := by
    refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
    have h2 := quasicoherentPullbackSectionsIso_hom_one_tmul B₂ C ψ₂ M (u₄.hom a)
    exact (map_quasicoherentPullbackSectionsIso_one_tmul comm M a).trans
      ((map_pushoutBaseChange_inv_one_tmul _ hp u₄.hom u₂.hom u₃.inv a).trans h2).symm
  exact IsIso.of_isIso_fac_left key

end Affine

end DCAG.AlgebraicGeometry.ModuleBaseChange

end
