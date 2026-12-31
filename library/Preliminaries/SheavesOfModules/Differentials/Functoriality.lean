/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Differentials/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOfModules.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.SheavesOfModules.SquareZeroExtension
import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of differentials on ringed spaces

A commutative square of ringed spaces
```
  X' --f--> X
  |h'       |h
  v         v
  S' --g--> S
```
induces a canonical morphism from the pullback of the relative differentials of `h` to the
relative differentials of `h'`. It is uniquely determined by carrying the differential of a
local section to the differential of its pullback.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.compositeDerivation`: the relative derivation obtained
  from the upper-left corner of the square.
* `AlgebraicGeometry.SheafOfModules.IsDifferentialMap`: compatibility of a morphism of
  relative differentials with the universal derivations.
* `AlgebraicGeometry.SheafOfModules.differentialMap`: the canonical morphism
  `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`.

## Main results

* `AlgebraicGeometry.SheafOfModules.existsUnique_compositeDerivation`: the composite of the
  structural ring map with the pushforward of the universal derivation is the unique relative
  derivation with the expected value on local sections.
* `AlgebraicGeometry.SheafOfModules.existsUnique_differentialMap`: existence and uniqueness
  of the canonical morphism of differentials.

## Implementation notes

The characterizing condition is stated on the adjoint morphism into the pushforward of the
differentials, which simultaneously pins down the pullback and the pushforward descriptions.
The inverse-image description is a morphism of modules over `f⁻¹𝒪_X`, with the target carrying
its scalars restricted along `f⁻¹𝒪_X ⟶ 𝒪_{X'}`. `inverseImageDifferentialMap` is defined
through the canonical morphism; the map that Stacks builds independently from Tags 08RR and
08RS, and its agreement with the canonical morphism, are in
`StacksFrontier.Topology.Sheaves.Modules.Differentials.InverseImageFunctoriality`.

The structural morphism `h⁻¹ 𝒪_S ⟶ 𝒪_X` and the comorphism `𝒪_S ⟶ h_* 𝒪_X` it is adjoint to
are `DCAG.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap` and
`DCAG.Sheaves.RingedSpaceDifferentials.structureSheafMap`; only those two names are opened
from that namespace, so the differentials vocabulary of this file stays unambiguously in
`AlgebraicGeometry.SheafOfModules`.

Where the two spellings `(f ≫ g).base` and `f.base ≫ g.base` of a composite continuous map
meet, they are definitionally equal, so the comparison morphisms are stated without a
transport; a transport is used only across the genuinely non-trivial commutativity hypothesis
of the square.

## References

* [Stacks Project, Tag 08RU](https://stacks.math.columbia.edu/tag/08RU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

open DCAG.Sheaves.RingedSpaceDifferentials (inverseImageStructureMap structureSheafMap)

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The inverse image functor on sheaves of commutative rings is compatible with
composition. -/
noncomputable def pullbackCompIso {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    TopCat.Sheaf.pullback CommRingCat (f ≫ g) ≅
      TopCat.Sheaf.pullback CommRingCat g ⋙ TopCat.Sheaf.pullback CommRingCat f :=
  Adjunction.leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (f ≫ g))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f))

/-- Transposing a composite of structural morphisms across the inverse-image/pushforward
adjunctions is the composite of the transposes, up to the comparison of inverse images. -/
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
  simp [a]
  rfl

/-- The structural morphism is compatible with composition, through the comparison of
inverse images. -/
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
  exact h.trans (congrArg (fun q => ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (f.hom.base ≫ g.hom.base)).homEquiv C.sheaf A.sheaf).symm q) hcomp)

/-- The underlying continuous maps of a commutative square of ringed spaces commute. -/
theorem comp_base_eq_of_comp_eq {X' X S' S : RingedSpace.{u, u}} (f : X' ⟶ X) (h : X ⟶ S)
    (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    f.hom.base ≫ h.hom.base = h'.hom.base ≫ g.hom.base := by
  simpa only [AlgebraicGeometry.SheafedSpace.comp_hom_base] using
    congrArg (fun q => q.hom.base) hcomm

/-- The base-change morphism `f⁻¹h⁻¹𝒪_S ⟶ h'⁻¹𝒪_{S'}` of a commutative square. -/
noncomputable def inverseImageBaseChangeMap {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf) ⟶
      (TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf :=
  (pullbackCompIso f.hom.base h.hom.base).inv.app S.sheaf ≫
    eqToHom (congrArg (fun q : X'.carrier ⟶ S.carrier =>
      (TopCat.Sheaf.pullback CommRingCat q).obj S.sheaf)
      (comp_base_eq_of_comp_eq f h h' g hcomm)) ≫
    (pullbackCompIso h'.hom.base g.hom.base).hom.app S.sheaf ≫
    (TopCat.Sheaf.pullback CommRingCat h'.hom.base).map (inverseImageStructureMap g)

/-- The transpose of `inverseImageBaseChangeMap` across the adjunction for `f`. -/
private noncomputable def inverseImageBaseChangeStructureMap
    {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    (TopCat.Sheaf.pullback CommRingCat h.hom.base).obj S.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
        ((TopCat.Sheaf.pullback CommRingCat h'.hom.base).obj S'.sheaf) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).homEquiv _ _)
    (inverseImageBaseChangeMap f h h' g hcomm)

/-- The structural morphism transports along an equality of morphisms of ringed spaces. -/
private theorem inverseImageStructureMap_cast {X S : RingedSpace.{u, u}} (p q : X ⟶ S)
    (hpq : p = q) :
    eqToHom (congrArg (fun b : X.carrier ⟶ S.carrier =>
      (TopCat.Sheaf.pullback CommRingCat b).obj S.sheaf)
      (congrArg (fun k : X ⟶ S => k.hom.base) hpq)) ≫
        inverseImageStructureMap q = inverseImageStructureMap p := by
  cases hpq
  rfl

/-- The square of sheaves of commutative rings on `X'` attached to a commutative square of
ringed spaces commutes:
```
  f⁻¹h⁻¹𝒪_S ---> f⁻¹𝒪_X
      |             |
      v             v
  h'⁻¹𝒪_{S'} --->  𝒪_{X'}
```
-/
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

/-- The base-change morphism of a commutative square makes the square of structural
morphisms commute. -/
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

/-- The composite of `f^♯` with the pushforward of the universal derivation is an
`S`-derivation, and it is the unique one whose value on every local section `a` is the
universal derivation of `f^♯ a`. -/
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
  have hsq' := congrArg (fun q => q.hom)
    (inverseImageBaseChangeStructureMap_compat f h h' g hcomm)
  let φ := (structureSheafMap f).hom
  let ψ := (inverseImageBaseChangeStructureMap f h h' g hcomm).hom
  let ι' := ((TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
    (inverseImageStructureMap h')).hom
  let Ωpush := PresheafOfModules.pushforward₀OfCommRingCat
    (Opens.map f.hom.base) X'.presheaf |>.obj M'.val
  let dpush : PresheafOfModulesOfCommRing.Derivation (F := 𝟭 (Opens X.carrier)) Ωpush ι' := {
    d := fun {U} => (universalDerivation
      (inverseImageStructureMap h')).d (X := (Opens.map f.hom.base).op.obj U)
    d_mul {U} a b := (universalDerivation (inverseImageStructureMap h')).d_mul
      (X := (Opens.map f.hom.base).op.obj U) a b
    d_map i a := (universalDerivation (inverseImageStructureMap h')).d_map
      ((Opens.map f.hom.base).op.map i) a
    d_app {U} a := (universalDerivation (inverseImageStructureMap h')).d_app
      (X := (Opens.map f.hom.base).op.obj U) a
  }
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

/-- The relative derivation obtained from the upper-left corner of the square. -/
noncomputable def compositeDerivation {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g) :
    SheafDerivation (inverseImageStructureMap h)
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj
        (moduleOfDifferentials (inverseImageStructureMap h'))) :=
  Classical.choose (existsUnique_compositeDerivation f h h' g hcomm)

/-- The composite derivation takes the expected value on local sections. -/
private theorem compositeDerivation_d {X' X S' S : RingedSpace.{u, u}}
    (f : X' ⟶ X) (h : X ⟶ S) (h' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ h = h' ≫ g)
    (U : Opens X.carrier) (a : X.presheaf.obj (.op U)) :
    (compositeDerivation f h h' g hcomm).d a = (universalDerivation
      (inverseImageStructureMap h')).d ((f.hom.c.app (.op U)).hom a) :=
  (Classical.choose_spec (existsUnique_compositeDerivation f h h' g hcomm)).1 U a

/-- A map of relative differentials is compatible with universal derivations on
each open subset of the target space. -/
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

/-- The canonical morphism of differentials for a commutative square of ringed spaces exists
and is uniquely determined by its action on differentials of local sections. -/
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
