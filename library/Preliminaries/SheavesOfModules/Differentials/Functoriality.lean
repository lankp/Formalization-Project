/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Differentials/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials

/-!
# Differentials of a commutative square of ringed spaces

## Main definitions

* `AlgebraicGeometry.SheafOfModules.inverseImageBaseChangeMap`: the morphism `f⁻¹ h⁻¹ 𝒪_S ⟶ h'⁻¹
  𝒪_{S'}` of a commutative square.
* `AlgebraicGeometry.SheafOfModules.compositeDerivation`: the derivation of `𝒪_X` into `f_*
  Ω_{X'/S'}`.
* `AlgebraicGeometry.SheafOfModules.IsDifferentialMap`: a morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` is
  compatible with the universal derivations.

## Main results

* `AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap`: There is exactly one morphism
  `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` compatible with the universal derivations.

## References

* [Stacks Project, Tag 08RU](https://stacks.math.columbia.edu/tag/08RU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

open DCAG.Sheaves.RingedSpaceDifferentials (inverseImageStructureMap structureSheafMap)

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The inverse image along `f ≫ g` is the composition of those along `g` and `f`. -/
noncomputable def pullbackCompIso {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    TopCat.Sheaf.pullback CommRingCat (f ≫ g) ≅
      TopCat.Sheaf.pullback CommRingCat g ⋙ TopCat.Sheaf.pullback CommRingCat f :=
  Adjunction.leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f))

/-- The adjoint of a composition is the composition of the adjoints. -/
private theorem pullbackTranspose_comp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (F : TopCat.Sheaf CommRingCat.{u} C) (G : TopCat.Sheaf CommRingCat.{u} B)
    (H : TopCat.Sheaf CommRingCat.{u} A)
    (α : G ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj H)
    (β : F ⟶ (TopCat.Sheaf.pushforward CommRingCat g).obj G) :
    (pullbackCompIso f g).hom.app F ≫
      (TopCat.Sheaf.pullback CommRingCat f).map
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).homEquiv F G).symm β) ≫
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f).homEquiv G H).symm α =
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g)).homEquiv F H).symm
      (β ≫ (TopCat.Sheaf.pushforward CommRingCat g).map α) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g)
  let b := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f)
  have hi := Adjunction.homEquiv_leftAdjointUniq_hom_app a b F
  apply (a.homEquiv F H).injective
  rw [a.homEquiv_naturality_right]
  change a.homEquiv F _ ((Adjunction.leftAdjointUniq a b).hom.app F) ≫ _ = _
  rw [hi]
  change b.homEquiv F H _ = _
  rw [Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  exact (congrArg₂ (fun x y ↦ x ≫ (TopCat.Sheaf.pushforward CommRingCat g).map y)
    (Equiv.apply_symm_apply _ β) (Equiv.apply_symm_apply _ α)).trans
      (Equiv.apply_symm_apply _ _).symm

/-- The morphism `(f ≫ g)⁻¹ 𝒪 ⟶ 𝒪` is the composition of those of `g` and `f`. -/
private theorem inverseImageStructureMap_comp {A B C : RingedSpace.{u, u}} (f : A ⟶ B)
    (g : B ⟶ C) :
    (pullbackCompIso f.hom.base g.hom.base).hom.app C.sheaf ≫
        (TopCat.Sheaf.pullback CommRingCat f.hom.base).map (inverseImageStructureMap g) ≫
        inverseImageStructureMap f =
      inverseImageStructureMap (f ≫ g) := by
  have hcomp : structureSheafMap g ≫
      (TopCat.Sheaf.pushforward CommRingCat g.hom.base).map (structureSheafMap f) =
      structureSheafMap (f ≫ g) := rfl
  have h := pullbackTranspose_comp f.hom.base g.hom.base C.sheaf B.sheaf A.sheaf
    (structureSheafMap f) (structureSheafMap g)
  exact h.trans (congrArg (fun q ↦ ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (f.hom.base ≫ g.hom.base)).homEquiv C.sheaf A.sheaf).symm q) hcomp)

/-- The continuous maps of a commutative square of ringed spaces commute. -/
theorem comp_base_eq_of_comp_eq {X' X S' S : RingedSpace.{u, u}} (f : X' ⟶ X) (h : X ⟶ S)
    (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    f.hom.base ≫ h.hom.base = h'.hom.base ≫ g.hom.base := by
  simpa only [AlgebraicGeometry.SheafedSpace.comp_hom_base] using
    congrArg (fun q ↦ q.hom.base) hcomm

/-- The morphism `f⁻¹ h⁻¹ 𝒪_S ⟶ h'⁻¹ 𝒪_{S'}` of a commutative square. -/
noncomputable def inverseImageBaseChangeMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf) ⟶
      (TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf :=
  (pullbackCompIso f.hom.base h.hom.base).inv.app S.sheaf ≫
    eqToHom (congrArg (fun q : X'.carrier ⟶ S.carrier ↦
      (TopCat.Sheaf.pullback CommRingCat q).obj S.sheaf)
      (comp_base_eq_of_comp_eq f h h' g hcomm)) ≫
    (pullbackCompIso h'.hom.base g.hom.base).hom.app S.sheaf ≫
    (TopCat.Sheaf.pullback CommRingCat h'.hom.base).map (inverseImageStructureMap g)

/-- The morphism `h⁻¹ 𝒪_S ⟶ f_* h'⁻¹ 𝒪_{S'}` of a commutative square. -/
private noncomputable def inverseImageBaseChangeStructureMap
    {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).homEquiv _ _)
    (inverseImageBaseChangeMap f h h' g hcomm)

/-- The morphism `h⁻¹ 𝒪_S ⟶ 𝒪_X` along an equality of morphisms. -/
private theorem inverseImageStructureMap_cast {X S : RingedSpace.{u, u}} (p q : X ⟶ S)
    (hpq : p = q) :
    eqToHom (congrArg (fun b : X.carrier ⟶ S.carrier ↦
      (TopCat.Sheaf.pullback CommRingCat b).obj S.sheaf)
      (congrArg (fun k : X ⟶ S ↦ k.hom.base) hpq)) ≫
        inverseImageStructureMap q = inverseImageStructureMap p := by
  cases hpq
  rfl

/-- The square of `f⁻¹ h⁻¹ 𝒪_S`, `f⁻¹ 𝒪_X`, `h'⁻¹ 𝒪_{S'}` and `𝒪_{X'}` commutes. -/
theorem inverseImageBaseChangeMap_comm {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).map (inverseImageStructureMap h) ≫
        inverseImageStructureMap f =
      inverseImageBaseChangeMap f h h' g hcomm ≫ inverseImageStructureMap h' := by
  refine (cancel_epi ((pullbackCompIso f.hom.base h.hom.base).hom.app S.sheaf)).mp ?_
  rw [inverseImageStructureMap_comp f h]
  dsimp only [inverseImageBaseChangeMap]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [inverseImageStructureMap_comp h' g]
  exact (inverseImageStructureMap_cast (f ≫ h) (h' ≫ g) hcomm).symm

/-- The square of `h⁻¹ 𝒪_S`, `𝒪_X`, `f_* h'⁻¹ 𝒪_{S'}` and `f_* 𝒪_{X'}` commutes. -/
private theorem inverseImageBaseChangeStructureMap_compat {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    inverseImageStructureMap h ≫ structureSheafMap f =
    inverseImageBaseChangeStructureMap f h h' g hcomm ≫
        (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
          (inverseImageStructureMap h') := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base
  let E := adj.homEquiv ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf)
    X'.sheaf
  apply E.symm.injective
  have hleft : E.symm (inverseImageStructureMap h ≫ structureSheafMap f) =
      (TopCat.Sheaf.pullback CommRingCat f.hom.base).map
        (inverseImageStructureMap h) ≫ inverseImageStructureMap f :=
    adj.homEquiv_naturality_left_symm (inverseImageStructureMap h)
      (structureSheafMap f)
  have hright : E.symm (inverseImageBaseChangeStructureMap f h h' g hcomm ≫
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (inverseImageStructureMap h')) =
      inverseImageBaseChangeMap f h h' g hcomm ≫ inverseImageStructureMap h' := by
    calc
      _ = (adj.homEquiv ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf)
            ((TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf)).symm
            (inverseImageBaseChangeStructureMap f h h' g hcomm) ≫
          inverseImageStructureMap h' :=
        adj.homEquiv_naturality_right_symm
          (inverseImageBaseChangeStructureMap f h h' g hcomm)
          (inverseImageStructureMap h')
      _ = _ := by
        congr 1
        simp [inverseImageBaseChangeStructureMap, adj]
  rw [hleft, hright]
  exact inverseImageBaseChangeMap_comm f h h' g hcomm

/-- The direct image `f_* d` of the derivation into the sheaf of differentials of `h'`. -/
private noncomputable def pushforwardUniversalDerivation {X' X S' : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h' : X' ⟶ S') :
    PresheafOfModulesOfCommRing.Derivation (F := 𝟭 (Opens X.carrier))
      ((PresheafOfModules.pushforward₀OfCommRingCat (Opens.map f.hom.base) X'.presheaf).obj
        (moduleOfDifferentials (inverseImageStructureMap h')).val)
      ((TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
        (inverseImageStructureMap h')).hom where
  d {U} := (universalDerivation (inverseImageStructureMap h')).d
    (X := (Opens.map f.hom.base).op.obj U)
  d_mul {U} a b := (universalDerivation (inverseImageStructureMap h')).d_mul
    (X := (Opens.map f.hom.base).op.obj U) a b
  d_map i a := (universalDerivation (inverseImageStructureMap h')).d_map
    ((Opens.map f.hom.base).op.map i) a
  d_app {U} a := (universalDerivation (inverseImageStructureMap h')).d_app
    (X := (Opens.map f.hom.base).op.obj U) a

/-- The composition of `𝒪_X ⟶ f_* 𝒪_{X'}` with `f_* d` is an `S`-derivation. -/
@[stacks 08RU "composite derivation"]
theorem existsUnique_compositeDerivation {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ h = h' ≫ g) :
    ∃! D : SheafDerivation (inverseImageStructureMap h)
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj
        (moduleOfDifferentials (inverseImageStructureMap h'))),
      ∀ (U : Opens X.carrier) (a : X.presheaf.obj (.op U)),
        D.d a = (universalDerivation
          (inverseImageStructureMap h')).d ((f.hom.c.app (.op U)).hom a) := by
  let M' := moduleOfDifferentials (inverseImageStructureMap h')
  have hsq' := congrArg (fun q ↦ q.hom)
    (inverseImageBaseChangeStructureMap_compat f h h' g hcomm)
  let φ := (structureSheafMap f).hom
  let ψ := (inverseImageBaseChangeStructureMap f h h' g hcomm).hom
  let Ωpush := PresheafOfModules.pushforward₀OfCommRingCat
    (Opens.map f.hom.base) X'.presheaf |>.obj M'.val
  let dpush := pushforwardUniversalDerivation f h'
  let D : SheafDerivation (inverseImageStructureMap h)
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj M') := by
    change PresheafOfModulesOfCommRing.Derivation' ((PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))).obj Ωpush)
        (inverseImageStructureMap h).hom
    exact SheafDifferentials.compDeriv dpush φ ψ hsq'
  refine ⟨D, ?_, ?_⟩
  · intro U a
    change (SheafDifferentials.compDeriv dpush φ ψ
      hsq').d a = _
    exact SheafDifferentials.compDeriv_d dpush φ ψ
      hsq' (U := .op U) a
  · intro D' hD'
    apply PresheafOfModulesOfCommRing.Derivation.ext
    ext U a
    change D'.d a = (SheafDifferentials.compDeriv dpush φ ψ
      hsq').d a
    rw [hD' U.unop a]
    exact (SheafDifferentials.compDeriv_d dpush φ ψ
      hsq' (U := U) a).symm

/-- The derivation of `𝒪_X` into `f_* Ω_{X'/S'}`. -/
noncomputable def compositeDerivation {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    SheafDerivation (inverseImageStructureMap h)
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj
        (moduleOfDifferentials (inverseImageStructureMap h'))) :=
  Classical.choose (existsUnique_compositeDerivation f h h' g hcomm)

/-- The derivation `compositeDerivation` on sections. -/
private theorem compositeDerivation_d {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g)
    (U : Opens X.carrier) (a : X.presheaf.obj (.op U)) :
    (compositeDerivation f h h' g hcomm).d a = (universalDerivation
      (inverseImageStructureMap h')).d ((f.hom.c.app (.op U)).hom a) :=
  (Classical.choose_spec (existsUnique_compositeDerivation f h h' g hcomm)).1 U a

/-- A morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` is compatible with the universal derivations. -/
def IsDifferentialMap {X' X S' S : RingedSpace.{u, u}} (f : X' ⟶ X) (h : X ⟶ S)
    (h' : X' ⟶ S')
    (c : (RingedSpaceModuleAdjunction.modulePullback f).obj
      (moduleOfDifferentials (inverseImageStructureMap h)) ⟶
        moduleOfDifferentials (inverseImageStructureMap h')) : Prop :=
  ∀ (U : Opens X.carrier) (a : X.presheaf.obj (.op U)),
    (((RingedSpaceModuleAdjunction.homEquiv f
      (moduleOfDifferentials (inverseImageStructureMap h'))
      (moduleOfDifferentials (inverseImageStructureMap h))) c).val.app (.op U)).hom
        ((universalDerivation (inverseImageStructureMap h)).d a) =
      (universalDerivation (inverseImageStructureMap h')).d
        ((f.hom.c.app (.op U)).hom a)

/-- There is exactly one morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` compatible with the universal
derivations. -/
@[stacks 08RU "canonical map and uniqueness", ega "IV 16.4.3" "(16.4.3.6),(16.4.3.7)"]
theorem existsUnique_differentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ h = h' ≫ g) :
    ∃! c : (RingedSpaceModuleAdjunction.modulePullback f).obj
        (moduleOfDifferentials (inverseImageStructureMap h)) ⟶
      moduleOfDifferentials (inverseImageStructureMap h'),
      IsDifferentialMap f h h' c := by
  let Ω := moduleOfDifferentials (inverseImageStructureMap h)
  let Ω' := moduleOfDifferentials (inverseImageStructureMap h')
  let d := universalDerivation (inverseImageStructureMap h)
  let D := compositeDerivation f h h' g hcomm
  let e := RingedSpaceModuleAdjunction.homEquiv f Ω' Ω
  obtain ⟨m, hm, hmunique⟩ := universalDerivation_isUniversal
    (inverseImageStructureMap h) ((RingedSpaceModuleAdjunction.modulePushforward f).obj Ω') D
  let c := e.symm m
  have hc : e c = m := Equiv.apply_symm_apply e m
  refine ⟨c, ?_, ?_⟩
  · intro U a
    have hfac' : (m.val.app (.op U)).hom (d.d a) = D.d a := congrArg (fun δ : SheafDerivation
        (inverseImageStructureMap h) ((RingedSpaceModuleAdjunction.modulePushforward f).obj Ω') =>
          δ.d a) hm
    have hcomp := compositeDerivation_d f h h' g hcomm U a
    change (((e c).val.app (.op U)).hom) (d.d a) =
      (universalDerivation (inverseImageStructureMap h')).d
        ((f.hom.c.app (.op U)).hom a)
    rw [hc]
    exact hfac'.trans hcomp
  · intro c' hc'
    have hfac' : d.postcomp (e c').val = D := by
      ext U a
      have hc := hc' U.unop a
      change ((e c').val.app U).hom (d.d a) = D.d a
      exact hc.trans (compositeDerivation_d f h h' g hcomm U.unop a).symm
    exact e.injective ((hmunique (e c') hfac').trans hc.symm)

/-- The canonical map `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`. -/
noncomputable def differentialMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (RingedSpaceModuleAdjunction.modulePullback f).obj
      (moduleOfDifferentials (inverseImageStructureMap h)) ⟶
        moduleOfDifferentials (inverseImageStructureMap h') :=
  Classical.choose (existsUnique_differentialMap f h h' g hcomm)

end AlgebraicGeometry.SheafOfModules
