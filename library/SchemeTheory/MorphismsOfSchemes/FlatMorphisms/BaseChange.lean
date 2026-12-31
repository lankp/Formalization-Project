/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.Stability
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.Flat.BaseChange
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of flat modules

The pullback of a quasi-coherent module flat over the base to a base change is flat over the new
base.

## Main results

* `AlgebraicGeometry.modulePullback_isFlatOverAt`: flatness at a point.
* `AlgebraicGeometry.modulePullback_isFlatOver`: flatness everywhere.

## References

* [Stacks Project, Tag 01U8](https://stacks.math.columbia.edu/tag/01U8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Pullback of modules along `g` followed by pullback along `f` is pullback along `f ≫ g`. -/
private noncomputable def schemeModulePullbackComp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback g.toLRSHom.toShHom ⋙ modulePullback f.toLRSHom.toShHom ≅
      modulePullback (f ≫ g).toLRSHom.toShHom :=
  Scheme.Modules.pullbackComp f g

/-- Let `C` be a localization of `A ⊗[R] B`, compatibly with the maps from `A` and `B`. If an
`A`-module `M` is flat over `R`, its base change `N` to `C` is flat over `B`. -/
private theorem flat_isBaseChange_of_isLocalization {R A B C M N : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra A C] [Algebra B C]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module A N] [Module B N] [Module C N] [IsScalarTower A C N]
    [IsScalarTower B C N]
    (φ : TensorProduct R A B →+* C)
    (hleft : φ.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap A C)
    (hright : φ.comp Algebra.TensorProduct.includeRight.toRingHom = algebraMap B C)
    (W : Submonoid (TensorProduct R A B)) (hW : letI := φ.toAlgebra; IsLocalization W C)
    [Module.Flat R M] (h : M →ₗ[A] N) (hh : IsBaseChange C h) : Module.Flat B N := by
  let : Algebra B (TensorProduct R A B) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (TensorProduct R A B) C := φ.toAlgebra
  have : IsLocalization W C := hW
  have : IsScalarTower A (TensorProduct R A B) C := IsScalarTower.of_algebraMap_eq' hleft.symm
  have : IsScalarTower B (TensorProduct R A B) C := IsScalarTower.of_algebraMap_eq' hright.symm
  exact (Module.Flat.baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization R
    (R' := B) W h hh).1 inferInstance

/-- The stalk of a pulled back module is the base change of the stalk of the module. -/
private theorem exists_isBaseChange_modulePullback_stalk {X' X : Scheme.{u}} (p : X' ⟶ X)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (t : X') :
    let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf (p.base t)
    let P := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((modulePullback p.toLRSHom.toShHom).obj F).val.presheaf t
    letI : Algebra (X.presheaf.stalk (p.base t)) (X'.presheaf.stalk t) :=
      (p.stalkMap t).hom.toAlgebra
    letI : Module (X.presheaf.stalk (p.base t)) P := Module.compHom P (p.stalkMap t).hom
    haveI : IsScalarTower (X.presheaf.stalk (p.base t)) (X'.presheaf.stalk t) P :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ h : M →ₗ[X.presheaf.stalk (p.base t)] P, IsBaseChange (X'.presheaf.stalk t) h := by
  intro M P
  let : Algebra (X.presheaf.stalk (p.base t)) (X'.presheaf.stalk t) := (p.stalkMap t).hom.toAlgebra
  let : Module (X.presheaf.stalk (p.base t)) P := Module.compHom P (p.stalkMap t).hom
  have : IsScalarTower (X.presheaf.stalk (p.base t)) (X'.presheaf.stalk t) P :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e : TensorProduct (X.presheaf.stalk (p.base t)) (X'.presheaf.stalk t) M
      ≃ₗ[X'.presheaf.stalk t] P :=
    (Classical.choose (exists_modulePullbackStalkLinearEquiv p.toLRSHom.toShHom F t)).symm
  exact ⟨(e.restrictScalars (X.presheaf.stalk (p.base t))).toLinearMap ∘ₗ TensorProduct.mk _ _ M 1,
    IsBaseChange.of_equiv e fun _ => rfl⟩

/-- If `F` is flat over `S` at the image of `t` in `X`, its pullback to `X ×_S S'` is flat over `S'`
at `t`. -/
private theorem pullback_module_flatOverAt
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (t : (Limits.pullback f g).carrier)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) [F.IsQuasicoherent]
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F
      ((Limits.pullback.fst f g).base t)) :
    AlgebraicGeometry.IsFlatOverAt (Limits.pullback.snd f g).toLRSHom.toShHom
      ((modulePullback (Limits.pullback.fst f g).toLRSHom.toShHom).obj F) t := by
  let pX : Limits.pullback f g ⟶ X := Limits.pullback.fst f g
  let pY : Limits.pullback f g ⟶ S' := Limits.pullback.snd f g
  let x := pX.base t
  let hxy : (pX ≫ f).base t = (pY ≫ g).base t :=
    congrArg (fun k : Limits.pullback f g ⟶ S => k.base t) Limits.pullback.condition
  let R := S.presheaf.stalk ((pX ≫ f).base t)
  let A := X.presheaf.stalk x
  let B := S'.presheaf.stalk (pY.base t)
  let C := (Limits.pullback f g).presheaf.stalk t
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let : Algebra R B :=
    ((eqToHom (congrArg S.presheaf.stalk hxy)) ≫ g.stalkMap (pY.base t)).hom.toAlgebra
  obtain ⟨φ, hleft, hright, W, hlocal⟩ :=
    AlgebraicGeometry.BaseChangeStalk.pullback_stalk_isLocalization f g t
  let : Algebra A C := (pX.stalkMap t).hom.toAlgebra
  let : Algebra B C := (pY.stalkMap t).hom.toAlgebra
  let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x
  let : Module R M := Module.compHom M (f.stalkMap x).hom
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R M := hF
  obtain ⟨h, hh⟩ := exists_isBaseChange_modulePullback_stalk pX F t
  let P := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
    ((modulePullback pX.toLRSHom.toShHom).obj F).val.presheaf t
  let : Module A P := Module.compHom P (algebraMap A C)
  let : Module B P := Module.compHom P (algebraMap B C)
  have : IsScalarTower A C P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower B C P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change Module.Flat B P
  exact flat_isBaseChange_of_isLocalization (R := R) (A := A) (B := B) (C := C) φ hleft hright W
    hlocal h hh

/-- **Stacks 01U8.** In a cartesian square `X' = X ×_S S'`, the pullback to `X'` of a quasi-coherent
module on `X` that is flat over `S` at the image of `x'` is flat over `S'` at `x'`. -/
@[stacks 01U8 "flatness at a point",
  ega "IV 2.1.4" "pointwise statement",
  sga "3 V 7.4" "(i) base change"]
public lemma modulePullback_isFlatOverAt
    {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (h : IsPullback g' f' f g)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) [F.IsQuasicoherent]
    (x' : X') (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F (g' x')) :
    AlgebraicGeometry.IsFlatOverAt f'.toLRSHom.toShHom
      ((modulePullback g'.toLRSHom.toShHom).obj F) x' := by
  let e := h.isoPullback
  let t := e.hom x'
  have hfst : e.hom ≫ Limits.pullback.fst f g = g' := by
    simp [e]
  have hsnd : e.hom ≫ Limits.pullback.snd f g = f' := by
    simp [e]
  have hpoint : g' x' = (Limits.pullback.fst f g) t := by
    have hpoint' := congrArg (fun k : X' ⟶ X => k x') hfst
    simpa [t] using hpoint'.symm
  rw [hpoint] at hF
  have hcanonical := pullback_module_flatOverAt f g t F hF
  have hflatAt : AlgebraicGeometry.IsFlatOverAt
      (e.hom ≫ Limits.pullback.snd f g).toLRSHom.toShHom
      ((modulePullback e.hom.toLRSHom.toShHom).obj
        ((modulePullback (Limits.pullback.fst f g).toLRSHom.toShHom).obj F)) x' := by
    have heFlat : AlgebraicGeometry.IsFlatAt e.hom.toLRSHom.toShHom x' :=
      (Flat.iff_flat_stalkMap e.hom).mp inferInstance x'
    apply (AlgebraicGeometry.isFlatOverAt_iff_modulePullback_isFlatOverAt
      e.hom (Limits.pullback.snd f g)
      ((modulePullback (Limits.pullback.fst f g).toLRSHom.toShHom).obj F)
      x' heFlat).mp
    simpa [t] using hcanonical
  rw [hsnd] at hflatAt
  have ecomp := (schemeModulePullbackComp e.hom (Limits.pullback.fst f g)).app F
  have ecomp' :
      (modulePullback e.hom.toLRSHom.toShHom).obj
          ((modulePullback (Limits.pullback.fst f g).toLRSHom.toShHom).obj F) ≅
        (modulePullback g'.toLRSHom.toShHom).obj F := by
    simpa only [hfst, Functor.comp_obj] using ecomp
  exact isFlatOverAt_of_moduleIso f'.toLRSHom.toShHom ecomp' x' hflatAt

/-- **Stacks 01U8.** In a cartesian square `X' = X ×_S S'`, the pullback to `X'` of a quasi-coherent
module on `X` flat over `S` is flat over `S'`. -/
@[stacks 01U8 "global flatness", ega "IV 2.1.4" "global module case"]
public lemma modulePullback_isFlatOver
    {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (h : IsPullback g' f' f g)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) [F.IsQuasicoherent]
    (hF : AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F) :
    AlgebraicGeometry.IsFlatOver f'.toLRSHom.toShHom
      ((modulePullback g'.toLRSHom.toShHom).obj F) := by
  intro x'
  exact modulePullback_isFlatOverAt h F x' (hF (g' x'))

end AlgebraicGeometry
