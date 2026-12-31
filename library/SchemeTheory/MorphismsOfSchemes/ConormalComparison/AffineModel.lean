/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/AffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The conormal module of a closed immersion of affine schemes

For an ideal `I` of a ring `R`, let `k : Spec (R ⧸ I) ⟶ Spec R` be the closed immersion. The global
sections of the pullback of its ideal sheaf along `k` are `I / I²`.

## Main definitions

* `DCAG.Conormal.AffineModel.extendScalarsIsoCotangent`: the isomorphism `(R ⧸ I) ⊗_R I ≅ I / I²`.
* `DCAG.Conormal.AffineModel.idealTildeΓIsoCotangent`: the isomorphism `Γ(Spec R, k_* k^* I^~) ≅ I /
  I²`.

## Main results

* `DCAG.Conormal.AffineModel.idealTildeΓIsoCotangent_unit_toOpen`: it sends the section of `a ∈ I`
  to the class of `a`.
* `DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent`: the same for the ideal sheaf of `k`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01IN](https://stacks.math.columbia.edu/tag/01IN)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.ClosedImmersion.IdealSheafAffine
open scoped ChangeOfRings

universe u

namespace DCAG.Conormal.AffineModel

variable (R : CommRingCat.{u}) (I : Ideal R)

/-! ### The module `I / I²` -/

/-- The isomorphism of `R`-modules `(R ⧸ I) ⊗_R I ≅ I / I²`. -/
def extendScalarsIsoCotangent :
    (ModuleCat.restrictScalars (quotHom I).hom).obj
        ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)) ≅
      ModuleCat.of R I.Cotangent :=
  (TensorProduct.quotTensorEquivQuotSMul (ModuleCat.of R I) I).toModuleIso

/-- The isomorphism `(R ⧸ I) ⊗_R I ≅ I / I²` sends `1 ⊗ a` to the class of `a`. -/
theorem extendScalarsIsoCotangent_one_tmul (a : I) :
    (extendScalarsIsoCotangent R I).hom.hom ((1 : quotRing I) ⊗ₜ[R, (quotHom I).hom] a) =
      I.toCotangent a :=
  TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (M := ModuleCat.of R I) I a

/-! ### The computation for `I^~` -/

/-- The isomorphism on global sections of `k_* k^* I^~ ≅ k_* ((R ⧸ I) ⊗_R I)^~`. -/
def pullbackTildeΓComparison :
    (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
          ((Scheme.Modules.pullback (Spec.map (quotHom I))).obj
            (tilde (ModuleCat.of R I)))) ≅
      (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
          (tilde ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)))) :=
  (Scheme.Modules.pushforward (Spec.map (quotHom I)) ⋙ moduleSpecΓFunctor).mapIso
    ((pullbackTildeIso R (quotRing I) (quotHom I)).app (ModuleCat.of R I))

/-- The global sections of `k_* ((R ⧸ I) ⊗_R I)^~` are `(R ⧸ I) ⊗_R I`, as an `R`-module. -/
def tildeΓIsoExtendScalars :
    (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
          (tilde ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)))) ≅
      (ModuleCat.restrictScalars (quotHom I).hom).obj
        ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)) :=
  (pushforwardΓIso R (quotRing I) (quotHom I)).app _ ≪≫
    (ModuleCat.restrictScalars (quotHom I).hom).mapIso
      (tilde.toTildeΓNatIso.app
        ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I))).symm

/-- The isomorphism `tildeΓIsoExtendScalars` sends the section of an element to the element. -/
theorem tildeΓIsoExtendScalars_toOpen
    (z : (ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)) :
    (tildeΓIsoExtendScalars R I).hom.hom
        (tilde.toOpen ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)) ⊤ z) =
      z :=
  (tilde.toTildeΓNatIso.app
    ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I))).hom_inv_id_apply z

/-- The global sections of `k_* ((R ⧸ I) ⊗_R I)^~` are `I / I²`. -/
def pullbackTildeΓIsoCotangent :
    (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
          (tilde ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)))) ≅
      ModuleCat.of R I.Cotangent :=
  tildeΓIsoExtendScalars R I ≪≫ extendScalarsIsoCotangent R I

/-- The isomorphism `pullbackTildeΓIsoCotangent` sends the section of `1 ⊗ a` to the class of `a`.
-/
theorem pullbackTildeΓIsoCotangent_toOpen (a : I) :
    (pullbackTildeΓIsoCotangent R I).hom.hom
        (tilde.toOpen ((ModuleCat.extendScalars (quotHom I).hom).obj (ModuleCat.of R I)) ⊤
          ((1 : quotRing I) ⊗ₜ[R, (quotHom I).hom] a)) =
      I.toCotangent a :=
  (congrArg (extendScalarsIsoCotangent R I).hom.hom
    (tildeΓIsoExtendScalars_toOpen R I _)).trans (extendScalarsIsoCotangent_one_tmul R I a)

/-- The global sections of `k_* k^* I^~` are `I / I²`. -/
def idealTildeΓIsoCotangent :
    (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
          ((Scheme.Modules.pullback (Spec.map (quotHom I))).obj
            (tilde (ModuleCat.of R I)))) ≅
      ModuleCat.of R I.Cotangent :=
  pullbackTildeΓComparison R I ≪≫ pullbackTildeΓIsoCotangent R I

/-- The isomorphism `Γ(Spec R, k_* k^* I^~) ≅ I / I²` sends the pullback of the section of `a ∈ I`
to the class of `a`. -/
theorem idealTildeΓIsoCotangent_unit_toOpen (a : I) :
    (idealTildeΓIsoCotangent R I).hom.hom
        (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotHom I))).unit.app
          (tilde (ModuleCat.of R I))).val.app (.op ⊤)
            (tilde.toOpen (ModuleCat.of R I) ⊤ a)) =
      I.toCotangent a :=
  (congrArg (pullbackTildeΓIsoCotangent R I).hom.hom
    (pullbackTildeIso_hom_app_unit_toOpen R (quotRing I) (quotHom I) (ModuleCat.of R I) a)).trans
    (pullbackTildeΓIsoCotangent_toOpen R I a)

/-! ### Passing from `I^~` to the ideal sheaf -/

/-- The unit of the adjunction of `k^*` and `k_*` commutes with the inverse of an isomorphism of
modules. -/
theorem unit_app_comp_map_inv {M N : (Spec R).Modules} (e : M ≅ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotHom I))).unit.app N ≫
        (Scheme.Modules.pullback (Spec.map (quotHom I)) ⋙
          Scheme.Modules.pushforward (Spec.map (quotHom I))).map e.inv =
      e.inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (quotHom I))).unit.app M := by
  rw [← (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotHom I))).unit.naturality
    e.inv]
  rfl

/-- Let `e : I^~ ≅ ℐ(k)` be an isomorphism over `𝒪`. It sends the section of `b ∈ I` to a section
with image `b` in `R`. -/
private theorem ι_app_hom_toOpen
    (e : tilde (ModuleCat.of R I) ≅ kernel (quotUnitHom I))
    (he : e.hom ≫ kernel.ι (quotUnitHom I) =
      tilde.map (ModuleCat.ofHom (Submodule.subtype I)) ≫ tildeSelf.hom) (b : I) :
    (moduleSpecΓFunctor.map (kernel.ι (quotUnitHom I))).hom
        ((moduleSpecΓFunctor.map e.hom).hom ((tilde.toOpen (ModuleCat.of R I) ⊤).hom b)) =
      (tilde.toOpen (ModuleCat.of R R) ⊤).hom (b : R) := by
  have he₂ := (moduleSpecΓFunctor.map_comp e.hom (kernel.ι (quotUnitHom I))).symm.trans
    ((moduleSpecΓFunctor.congr_map he).trans
      (moduleSpecΓFunctor.map_comp (tilde.map (ModuleCat.ofHom (Submodule.subtype I)))
        tildeSelf.hom))
  have hid : moduleSpecΓFunctor.map (tildeSelf (R := R)).hom = 𝟙 _ :=
    moduleSpecΓFunctor.map_id (tilde (ModuleCat.of R R))
  exact (congr($(he₂).hom ((tilde.toOpen (ModuleCat.of R I) ⊤).hom b))).trans
    ((congr($(hid).hom _)).trans
      (congr($(tilde.toOpen_map_app (ModuleCat.ofHom (Submodule.subtype I)) ⊤).hom b)))

/-- Let `e : I^~ ≅ ℐ(k)` be an isomorphism over `𝒪`. A section of `ℐ(k)` with image `a ∈ I` in `R`
comes from the section of `a`. -/
private theorem inv_app_eq_toOpen
    (e : tilde (ModuleCat.of R I) ≅ kernel (quotUnitHom I))
    (he : e.hom ≫ kernel.ι (quotUnitHom I) =
      tilde.map (ModuleCat.ofHom (Submodule.subtype I)) ≫ tildeSelf.hom) (a : I)
    (x : (moduleSpecΓFunctor (R := R)).obj (kernel (quotUnitHom I)))
    (hx : (moduleSpecΓFunctor.map (kernel.ι (quotUnitHom I))).hom x =
      (tilde.toOpen (ModuleCat.of R R) ⊤).hom (a : R)) :
    (moduleSpecΓFunctor.map e.inv).hom x = (tilde.toOpen (ModuleCat.of R I) ⊤).hom a := by
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso
    (tilde.toOpen (ModuleCat.of R I) ⊤)).2 ((moduleSpecΓFunctor.map e.inv).hom x)
  have hbx : (moduleSpecΓFunctor.map e.hom).hom
      ((tilde.toOpen (ModuleCat.of R I) ⊤).hom b) = x :=
    (congrArg (moduleSpecΓFunctor.map e.hom).hom hb).trans
      ((moduleSpecΓFunctor.mapIso e).inv_hom_id_apply x)
  have hba : b = a := Subtype.ext ((ConcreteCategory.bijective_of_isIso
    (tilde.toOpen (ModuleCat.of R R) ⊤)).1 ((ι_app_hom_toOpen R I e he b).symm.trans
      ((congrArg (moduleSpecΓFunctor.map (kernel.ι (quotUnitHom I))).hom hbx).trans hx)))
  exact hb.symm.trans (congrArg _ hba)

/-- For an ideal `I` of `R` and `k : Spec (R ⧸ I) ⟶ Spec R`, there is an isomorphism of the global
sections of `k_* k^* ℐ(k)` with `I / I²` that sends the pullback of a section with image `a ∈ I` in
`R` to the class of `a`. -/
theorem exists_idealSheafΓIsoCotangent :
    ∃ c : (moduleSpecΓFunctor (R := R)).obj
          ((Scheme.Modules.pushforward (Spec.map (quotHom I))).obj
            ((Scheme.Modules.pullback (Spec.map (quotHom I))).obj
              (DCAG.ClosedImmersion.idealSheaf
                (Spec.map (quotHom I)).toLRSHom.toShHom))) ≅ ModuleCat.of R I.Cotangent,
      ∀ (a : I) (x : (DCAG.ClosedImmersion.idealSheaf
          (Spec.map (quotHom I)).toLRSHom.toShHom).val.obj (.op ⊤)),
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (Spec.map (quotHom I)).toLRSHom.toShHom))).val.app (.op ⊤) x =
            (Scheme.ΓSpecIso R).inv (a : R) →
          c.hom.hom (((modulePullbackPushforwardAdjunction
              (Spec.map (quotHom I)).toLRSHom.toShHom).unit.app
                (DCAG.ClosedImmersion.idealSheaf
                  (Spec.map (quotHom I)).toLRSHom.toShHom)).val.app (.op ⊤) x) =
            I.toCotangent a := by
  obtain ⟨e, he⟩ := exists_tilde_iso_kernel_quotUnitHom I
  refine ⟨(moduleSpecΓFunctor (R := R)).mapIso
    ((Scheme.Modules.pullback (Spec.map (quotHom I)) ⋙
      Scheme.Modules.pushforward (Spec.map (quotHom I))).mapIso e.symm) ≪≫
      idealTildeΓIsoCotangent R I, fun a x hx ↦ ?_⟩
  have hkey : moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotHom I))).unit.app
          (kernel (quotUnitHom I))) ≫
        (moduleSpecΓFunctor.mapIso
          ((Scheme.Modules.pullback (Spec.map (quotHom I)) ⋙
            Scheme.Modules.pushforward (Spec.map (quotHom I))).mapIso e.symm) ≪≫
          idealTildeΓIsoCotangent R I).hom =
      moduleSpecΓFunctor.map e.inv ≫ moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotHom I))).unit.app
          (tilde (ModuleCat.of R I))) ≫ (idealTildeΓIsoCotangent R I).hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Functor.map_comp, unit_app_comp_map_inv, Functor.map_comp,
      Category.assoc]
  refine Eq.trans (congr($(hkey).hom x)) ?_
  exact Eq.trans (congrArg (fun y ↦ (idealTildeΓIsoCotangent R I).hom.hom
      ((moduleSpecΓFunctor.map ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (quotHom I))).unit.app (tilde (ModuleCat.of R I)))).hom y))
      (inv_app_eq_toOpen R I e he a x hx))
    (idealTildeΓIsoCotangent_unit_toOpen R I a)

end DCAG.Conormal.AffineModel
