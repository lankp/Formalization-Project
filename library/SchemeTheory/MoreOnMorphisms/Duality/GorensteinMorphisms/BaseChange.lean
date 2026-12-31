/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.BaseChange
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian

/-!
# Base change of the Gorenstein locus

## Main results

* `AlgebraicGeometry.Scheme.Hom.setOf_isGorensteinAt_pullback_eq_preimage`: the Gorenstein locus of
  a flat morphism locally of finite type commutes with base change.

## References

* [Stacks Project, Tag 0E0Q](https://stacks.math.columbia.edu/tag/0E0Q)
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Being Gorenstein is invariant under isomorphisms of schemes, for the local ring at a point. -/
private theorem isGorensteinLocalRing_stalk_iso {A B : Scheme.{u}} (e : A ≅ B) {x : A} {y : B}
    (h : e.hom x = y) [IsNoetherianRing (A.presheaf.stalk x)]
    [IsNoetherianRing (B.presheaf.stalk y)] :
    Dualizing.IsGorensteinLocalRing (A.presheaf.stalk x) ↔
      Dualizing.IsGorensteinLocalRing (B.presheaf.stalk y) := by
  subst h
  exact DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm

/-- Let `f` be locally of finite type.  Then the local rings of the fibres of `f` and of its base
change along `g` are Gorenstein at the same points. -/
private theorem fiber_stalk_isGorenstein_iff_pullback_of_locallyOfFiniteType
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType f]
    (x' : (pullback f g : Scheme.{u}))
    [IsLocallyNoetherian (f.fiber (f (pullback.fst f g x')))]
    [IsLocallyNoetherian ((pullback.snd f g).fiber (pullback.snd f g x'))] :
    Dualizing.IsGorensteinLocalRing
        ((f.fiber (f (pullback.fst f g x'))).presheaf.stalk (f.asFiber (pullback.fst f g x'))) ↔
      Dualizing.IsGorensteinLocalRing
        (((pullback.snd f g).fiber (pullback.snd f g x')).presheaf.stalk
          ((pullback.snd f g).asFiber x')) := by
  let y' := pullback.snd f g x'
  let z := (pullback.snd f g).asFiber x'
  let F := f.fiberToSpecResidueField (g y')
  let _ : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  let e : (pullback.snd f g).fiber y' ≅ pullback F
    (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (g y')) (Y'.residueField y')))) :=
      (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g)
        y').isoPullback
  have : LocallyOfFiniteType F :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField (g y'))))
  have : IsLocallyNoetherian (f.fiber (g y')) := LocallyOfFiniteType.isLocallyNoetherian F
  have : IsLocallyNoetherian (pullback F
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (g y')) (Y'.residueField y'))))) :=
    isLocallyNoetherian_of_isOpenImmersion e.inv
  have hxy : f (pullback.fst f g x') = g y' :=
    congrArg (fun k : pullback f g ⟶ Y ↦ k x') pullback.condition
  exact (isGorensteinLocalRing_stalk_iso (fiberIsoOfEq f hxy)
    (fiberIsoOfEq_hom_asFiber f hxy _ (fiberι_fst_isoPullback_hom_asFiber f g x'))).trans
      ((isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType
        (Y.residueField (g y')) (Y'.residueField y') _ F _ (e.hom z) rfl).trans
        (isGorensteinLocalRing_stalk_iso e rfl).symm)

/-- Let `f` be flat and locally of finite type.  Then the Gorenstein locus of the base change of `f`
along any morphism `g` is the inverse image of the Gorenstein locus of `f`. -/
@[stacks 0E0Q]
public theorem setOf_isGorensteinAt_pullback_eq_preimage {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [Flat f] [LocallyOfFiniteType f]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y' : Y', IsLocallyNoetherian ((pullback.snd f g).fiber y')) :
    {x' : (pullback f g : Scheme.{u}) | IsGorensteinAt (pullback.snd f g) hf' x'} =
      (pullback.fst f g).base ⁻¹' {x : X | IsGorensteinAt f hf x} := by
  ext x'
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  let _ := hf (f ((pullback.fst f g).base x'))
  let _ := hf' ((pullback.snd f g) x')
  have hiff := fiber_stalk_isGorenstein_iff_pullback_of_locallyOfFiniteType f g x'
  exact ⟨fun h ↦ ⟨Flat.stalkMap f ((pullback.fst f g).base x'), hiff.mpr h.2⟩,
    fun h ↦ ⟨Flat.stalkMap (pullback.snd f g) x', hiff.mp h.2⟩⟩

end AlgebraicGeometry.Scheme.Hom
