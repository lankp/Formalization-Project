/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.FibreLocalRing
public import SchemeTheory.Varieties.CohenMacaulayFieldChange.FieldExtension
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of Cohen–Macaulay morphisms

Let `f : X ⟶ Y` be a morphism with locally Noetherian fibres and `g : Y' ⟶ Y` locally of finite
type.

## Main results

* `AlgebraicGeometry.isCohenMacaulayLocalRing_fiber_pullback_iff`: the local rings of the fibres of
  `f` and of its base change are Cohen–Macaulay at the same points, if `f` or `g` is locally of
  finite type.
* `AlgebraicGeometry.isCohenMacaulayAt_pullback`: the base change of `f` is Cohen–Macaulay at the
  points over those at which `f` is.
* `AlgebraicGeometry.isCohenMacaulayAt_of_pullback_of_flat`,
  `AlgebraicGeometry.isCohenMacaulayAt_of_pullback_of_flat_base`: the converse, if `f` or `g` is
  flat at the point.

## References

* [Stacks Project, Tag 045T](https://stacks.math.columbia.edu/tag/045T)
-/

@[expose] public section

open CategoryTheory Limits
open RingTheory.Sequence
open IsLocalRing
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

/-- The local rings of a scheme locally of finite type over a field are essentially of finite type
over the field. -/
private lemma essFiniteType_fieldToStalk {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    (fieldToStalk f x).hom.EssFiniteType := by
  let S := Spec (CommRingCat.of k)
  let α : Γ(S, ⊤) ⟶ S.presheaf.stalk (f x) := S.presheaf.germ ⊤ (f x) trivial
  have hα : α.hom.EssFiniteType := by
    let _ : Algebra Γ(S, ⊤) (S.presheaf.stalk (f x)) := α.hom.toAlgebra
    have := (isAffineOpen_top S).isLocalization_stalk ⟨f x, trivial⟩
    exact Algebra.EssFiniteType.of_isLocalization _
      ((isAffineOpen_top S).primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl
  have h : fieldToStalk f x = (Scheme.ΓSpecIso (.of k)).inv ≫ α ≫ f.stalkMap x :=
    congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (Scheme.Hom.germ_stalkMap f ⊤ x trivial).symm
  rw [h]
  exact ((RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2).essFiniteType.comp
      hα).comp (LocallyOfFiniteType.stalkMap f x)

/-- Let `f` or `g` be locally of finite type.  Then the local rings of the fibres of `f` and of its
base change along `g` are Cohen–Macaulay at the same points.  See also [EGA IV, 6.7.2], [EGA IV,
6.7.8], [EGA IV, 6.8.2], [SGA 3, VIA 1.1.1]. -/
public theorem isCohenMacaulayLocalRing_fiber_pullback_iff
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h : LocallyOfFiniteType f ∨ LocallyOfFiniteType g)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y' : Y', IsLocallyNoetherian ((pullback.snd f g).fiber y'))
    (x' : (pullback f g : Scheme.{u})) :
    letI := hf (f (pullback.fst f g x'))
    letI := hf' (pullback.snd f g x')
    IsCohenMacaulayLocalRing
        ((f.fiber (f (pullback.fst f g x'))).presheaf.stalk (f.asFiber (pullback.fst f g x'))) ↔
      IsCohenMacaulayLocalRing
        (((pullback.snd f g).fiber (pullback.snd f g x')).presheaf.stalk
          ((pullback.snd f g).asFiber x')) := by
  let y' := pullback.snd f g x'
  let z := (pullback.snd f g).asFiber x'
  let F : f.fiber (g y') ⟶ Spec (.of (Y.residueField (g y'))) := f.fiberToSpecResidueField (g y')
  have := hf (f (pullback.fst f g x'))
  have := hf (g y')
  have := hf' y'
  let _ : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  let H := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) y'
  let e : (pullback.snd f g).fiber y' ≅ pullback F
    (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (g y')) (Y'.residueField y')))) :=
      H.isoPullback
  have : IsLocallyNoetherian (pullback F
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (g y')) (Y'.residueField y'))))) :=
    isLocallyNoetherian_of_isOpenImmersion e.inv
  have hxy : f (pullback.fst f g x') = g y' :=
    congrArg (fun k : pullback f g ⟶ Y ↦ k x') pullback.condition
  exact (isCohenMacaulayLocalRing_stalk_iff_of_isOpenImmersion (fiberIsoOfEq f hxy).hom
    (fiberIsoOfEq_hom_asFiber f hxy _ (fiberι_fst_isoPullback_hom_asFiber f g x'))).trans
      ((isCohenMacaulayLocalRing_stalk_baseChange_iff (Y.residueField (g y'))
        (Y'.residueField y') _ F _ (e.hom z) rfl
        (h.imp (fun (_ : LocallyOfFiniteType f) ↦
            have : LocallyOfFiniteType F :=
              inferInstanceAs (LocallyOfFiniteType (pullback.snd f _))
            essFiniteType_fieldToStalk F _)
          fun (_ : LocallyOfFiniteType g) ↦
            residueField_essFiniteType_of_locallyOfFiniteType g y')).trans
            (isCohenMacaulayLocalRing_stalk_iff_of_isOpenImmersion e.hom rfl).symm)

/-- Let `x'` be a point of `X ×[Y] Y'`.  If `f` is flat at the image of `x'`, then the second
projection is flat at `x'`.  The converse holds if `g` is flat at the image of `x'`. -/
private theorem isFlatAt_pullback_snd_of_isFlatAt_fst_and_converse {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (x' : (pullback f g : Scheme)) :
    (IsFlatAt f.toLRSHom.toShHom ((pullback.fst f g).base x') →
      IsFlatAt (pullback.snd f g).toLRSHom.toShHom x') ∧
    (IsFlatAt g.toLRSHom.toShHom ((pullback.snd f g).base x') →
      IsFlatAt (pullback.snd f g).toLRSHom.toShHom x' →
      IsFlatAt f.toLRSHom.toShHom ((pullback.fst f g).base x')) := by
  let pX : pullback f g ⟶ X := pullback.fst f g
  let pY : pullback f g ⟶ Y' := pullback.snd f g
  have hsq : (pX ≫ f).base x' = (pY ≫ g).base x' :=
    congrArg (fun k : pullback f g ⟶ Y ↦ k.base x') pullback.condition
  let R := Y.presheaf.stalk ((pX ≫ f).base x')
  let A := X.presheaf.stalk (pX.base x')
  let B := Y'.presheaf.stalk (pY.base x')
  let C := (pullback f g).presheaf.stalk x'
  let _ : Algebra R A := (f.stalkMap (pX.base x')).hom.toAlgebra
  let _ : Algebra R B :=
    ((eqToHom (congrArg Y.presheaf.stalk hsq)) ≫ g.stalkMap (pY.base x')).hom.toAlgebra
  let _ : Algebra A C := (pX.stalkMap x').hom.toAlgebra
  let _ : Algebra B C := (pY.stalkMap x').hom.toAlgebra
  obtain ⟨φ, hφX, hφY, M, hM⟩ := BaseChangeStalk.pullback_stalk_isLocalization f g x'
  let T := TensorProduct R A B
  let _ : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let _ := φ.toAlgebra
  have : IsScalarTower A T C := IsScalarTower.of_algebraMap_eq' hφX.symm
  have : IsScalarTower B T C := IsScalarTower.of_algebraMap_eq' hφY.symm
  have : IsLocalHom (algebraMap A C) := inferInstanceAs (IsLocalHom (pX.stalkMap x').hom)
  have key := Module.Flat.baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization
    (R := R) (S := A) (R' := B) (T := T) (S' := C) (M := A) (M' := C) M
    (Algebra.linearMap A C) (IsBaseChange.linearMap A C)
  refine ⟨fun h ↦ ?_, fun hg h ↦ ?_⟩
  · change (pY.stalkMap x').hom.Flat
    exact RingHom.flat_algebraMap_iff.mpr (key.1 (RingHom.flat_algebraMap_iff.mp h))
  · change (f.stalkMap (pX.base x')).hom.Flat
    exact RingHom.flat_algebraMap_iff.mpr <| key.2 (RingHom.flat_algebraMap_iff.mp h)
      (RingHom.flat_algebraMap_iff.mp <| RingHom.Flat.comp
        (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) hg)

/-- If `f` is Cohen–Macaulay at the image of `x'` and `g` is locally of finite type, then the base
change of `f` along `g` is Cohen–Macaulay at `x'`. -/
@[stacks 045T "part (1)", ega "IV 6.8.3" "(iii) CM, h loc fin type"]
public theorem isCohenMacaulayAt_pullback {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType g]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x' : (pullback f g : Scheme))
    (h : Scheme.Hom.IsCohenMacaulayAt f hf ((pullback.fst f g).base x')) :
    Scheme.Hom.IsCohenMacaulayAt (pullback.snd f g)
      (fun y' ↦ isLocallyNoetherian_fiber_pullback f g hf y') x' :=
  ⟨(isFlatAt_pullback_snd_of_isFlatAt_fst_and_converse f g x').1 h.1,
    (isCohenMacaulayLocalRing_fiber_pullback_iff f g (.inr ‹_›) hf
      (isLocallyNoetherian_fiber_pullback f g hf) x').mp h.2⟩

/-- If the base change of `f` along `g` is Cohen–Macaulay at `x'` and `f` is flat at the image of
`x'`, then `f` is Cohen–Macaulay there. -/
@[stacks 045T "part (2)"]
public theorem isCohenMacaulayAt_of_pullback_of_flat {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType g]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x' : (pullback f g : Scheme))
    (hflat : IsFlatAt f.toLRSHom.toShHom ((pullback.fst f g).base x'))
    (h : Scheme.Hom.IsCohenMacaulayAt (pullback.snd f g)
      (fun y' ↦ isLocallyNoetherian_fiber_pullback f g hf y') x') :
    Scheme.Hom.IsCohenMacaulayAt f hf ((pullback.fst f g).base x') :=
  ⟨hflat, (isCohenMacaulayLocalRing_fiber_pullback_iff f g (.inr ‹_›) hf
    (isLocallyNoetherian_fiber_pullback f g hf) x').mpr h.2⟩

/-- If the base change of `f` along `g` is Cohen–Macaulay at `x'` and `g` is flat at the image of
`x'`, then `f` is Cohen–Macaulay at the image of `x'`. -/
@[stacks 045T "part (3)", ega "IV 6.8.3" "(iii) converse, CM"]
public theorem isCohenMacaulayAt_of_pullback_of_flat_base {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType g]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x' : (pullback f g : Scheme))
    (hflat : IsFlatAt g.toLRSHom.toShHom ((pullback.snd f g).base x'))
    (h : Scheme.Hom.IsCohenMacaulayAt (pullback.snd f g)
      (fun y' ↦ isLocallyNoetherian_fiber_pullback f g hf y') x') :
    Scheme.Hom.IsCohenMacaulayAt f hf ((pullback.fst f g).base x') :=
  ⟨(isFlatAt_pullback_snd_of_isFlatAt_fst_and_converse f g x').2 hflat h.1,
    (isCohenMacaulayLocalRing_fiber_pullback_iff f g (.inr ‹_›) hf
      (isLocallyNoetherian_fiber_pullback f g hf) x').mpr h.2⟩

end AlgebraicGeometry
