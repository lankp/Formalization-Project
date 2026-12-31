/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import SchemeTheory.MoreOnMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Compositions of Gorenstein morphisms

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGorensteinAt_comp`: if `f` is Gorenstein at `x` and `g` at `f x`,
  then `f ≫ g` is Gorenstein at `x`.
* `AlgebraicGeometry.Scheme.Hom.isGorensteinAt_left_of_comp`,
  `AlgebraicGeometry.Scheme.Hom.isGorensteinAt_right_of_comp`: the converse, if `f` is flat at `x`.

## References

* [Stacks Project, Tag 0C11](https://stacks.math.columbia.edu/tag/0C11)
* [Stacks Project, Tag 0BJL](https://stacks.math.columbia.edu/tag/0BJL)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DCAG.Duality

/-- Let `B → C` be a flat local homomorphism with maximal ideal `m` of `B`, and let `I ≤ m`.  Then
`C / IC` is Gorenstein if and only if `B / I` and `C / mC` are. -/
private theorem isGorensteinLocalRing_quotientMap_iff {B C : Type*} [CommRing B] [CommRing C]
    [IsLocalRing B] [IsLocalRing C] [Algebra B C] [IsLocalHom (algebraMap B C)]
    [Module.Flat B C] (I : Ideal B) (hI : I ≤ IsLocalRing.maximalIdeal B)
    [IsNoetherianRing (B ⧸ I)] [IsLocalRing (B ⧸ I)]
    [IsNoetherianRing (C ⧸ I.map (algebraMap B C))]
    [IsLocalRing (C ⧸ I.map (algebraMap B C))]
    [IsNoetherianRing (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C))]
    [IsLocalRing (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C))] :
    Dualizing.IsGorensteinLocalRing (C ⧸ I.map (algebraMap B C)) ↔
      (Dualizing.IsGorensteinLocalRing (B ⧸ I) ∧
        Dualizing.IsGorensteinLocalRing
          (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C))) := by
  let J := I.map (algebraMap B C)
  let D := B ⧸ I
  let E := C ⧸ J
  have : Module.Flat D E := flat_quotient_map I
  have : IsLocalHom (algebraMap D E) := AlgebraicGeometry.isLocalHom_algebraMap_quotient_map I
  let L := (IsLocalRing.maximalIdeal D).map (algebraMap D E)
  let e : (E ⧸ L) ≃+* C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C) :=
    (Ideal.quotEquivOfEq (AlgebraicGeometry.map_maximalIdeal_quotient_map_eq I)).trans
      (AlgebraicGeometry.quotientQuotientRingEquiv J _ (Ideal.map_mono hI))
  have : IsLocalRing (E ⧸ L) := e.symm.isLocalRing
  have : IsNoetherianRing (E ⧸ L) := isNoetherianRing_of_ringEquiv _ e.symm
  exact (Dualizing.isGorensteinLocalRing_iff_of_flat D E).trans
    (and_congr_right fun _ ↦ isGorensteinLocalRing_ringEquiv_iff e)

end DCAG.Duality

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `f` be flat at `x`.  Then the local ring at `x` of the fibre of `f ≫ g` is Gorenstein if and
only if the local rings at `f x` of the fibre of `g` and at `x` of the fibre of `f` are. -/
private theorem isGorensteinLocalRing_fiber_comp_iff
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    [IsNoetherianRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))]
    [IsNoetherianRing ((g.fiber (g (f x))).presheaf.stalk (g.asFiber (f x)))]
    [IsNoetherianRing (((f ≫ g).fiber ((f ≫ g) x)).presheaf.stalk ((f ≫ g).asFiber x))]
    (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    Dualizing.IsGorensteinLocalRing
        (((f ≫ g).fiber ((f ≫ g) x)).presheaf.stalk ((f ≫ g).asFiber x)) ↔
      Dualizing.IsGorensteinLocalRing ((g.fiber (g (f x))).presheaf.stalk (g.asFiber (f x))) ∧
        Dualizing.IsGorensteinLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) := by
  let B := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  let _ : Algebra B C := (f.stalkMap x).hom.toAlgebra
  let I := Ideal.map (g.stalkMap (f x)).hom
    (IsLocalRing.maximalIdeal (Z.presheaf.stalk (g (f x))))
  let eG := quotientStalkEquivFiberStalk g (f x)
  let eF := quotientStalkEquivFiberStalk f x
  let eC := (Ideal.quotEquivOfEq (map_map_stalkMap_maximalIdeal_eq f g x)).trans
    (quotientStalkEquivFiberStalk (f ≫ g) x)
  have : IsLocalRing (B ⧸ I) := eG.symm.isLocalRing
  have : IsNoetherianRing (B ⧸ I) := isNoetherianRing_of_ringEquiv _ eG.symm
  have : IsLocalRing (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C)) := eF.symm.isLocalRing
  have : IsNoetherianRing (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C)) :=
    isNoetherianRing_of_ringEquiv _ eF.symm
  have : IsLocalRing (C ⧸ I.map (algebraMap B C)) := eC.symm.isLocalRing
  have : IsNoetherianRing (C ⧸ I.map (algebraMap B C)) := isNoetherianRing_of_ringEquiv _ eC.symm
  have : IsLocalHom (algebraMap B C) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat B C := RingHom.flat_algebraMap_iff.mpr hflat
  exact (DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff eC).symm.trans
    ((DCAG.Duality.isGorensteinLocalRing_quotientMap_iff (B := B) (C := C) I
      (IsLocalRing.map_maximalIdeal_le (g.stalkMap (f x)).hom)).trans
        (and_congr (DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff eG)
          (DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff eF)))

/-- Let `f` be flat at `x`.  Then `f ≫ g` is Gorenstein at `x` if and only if `f` is Gorenstein at
`x` and `g` is Gorenstein at `f x`. -/
private theorem isGorensteinAt_comp_iff_of_flatAt {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hg : ∀ z : Z, IsLocallyNoetherian (g.fiber z))
    (hfg : ∀ z : Z, IsLocallyNoetherian ((f ≫ g).fiber z)) (x : X)
    (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    IsGorensteinAt (f ≫ g) hfg x ↔ IsGorensteinAt f hf x ∧ IsGorensteinAt g hg (f x) :=
  have := hf (f x)
  have := hg (g (f x))
  have := hfg ((f ≫ g) x)
  (and_congr (isFlatAt_comp_iff f g x hflat)
    (isGorensteinLocalRing_fiber_comp_iff f g x hflat)).trans
      ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨hflat, h₃⟩, h₁, h₂⟩, fun ⟨⟨_, h₃⟩, h₁, h₂⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- If `f` is Gorenstein at `x` and `g` at `f x`, then `f ≫ g` is Gorenstein at `x`. -/
@[stacks 0C11 "part (1)"]
public theorem isGorensteinAt_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hg : ∀ z : Z, IsLocallyNoetherian (g.fiber z))
    (hfg : ∀ z : Z, IsLocallyNoetherian ((f ≫ g).fiber z)) (x : X)
    (hfx : IsGorensteinAt f hf x) (hgy : IsGorensteinAt g hg (f x)) :
    IsGorensteinAt (f ≫ g) hfg x :=
  (isGorensteinAt_comp_iff_of_flatAt f g hf hg hfg x hfx.1).mpr ⟨hfx, hgy⟩

/-- If `f ≫ g` is Gorenstein at `x` and `f` is flat at `x`, then `f` is Gorenstein at `x`. -/
@[stacks 0C11 "part (3), first morphism"]
public theorem isGorensteinAt_left_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hg : ∀ z : Z, IsLocallyNoetherian (g.fiber z))
    (hfg : ∀ z : Z, IsLocallyNoetherian ((f ≫ g).fiber z)) (x : X)
    (hcomp : IsGorensteinAt (f ≫ g) hfg x)
    (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    IsGorensteinAt f hf x :=
  ((isGorensteinAt_comp_iff_of_flatAt f g hf hg hfg x hflat).mp hcomp).1

/-- If `f ≫ g` is Gorenstein at `x` and `f` is flat at `x`, then `g` is Gorenstein at `f x`. -/
@[stacks 0C11 "part (3), second morphism"]
public theorem isGorensteinAt_right_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hg : ∀ z : Z, IsLocallyNoetherian (g.fiber z))
    (hfg : ∀ z : Z, IsLocallyNoetherian ((f ≫ g).fiber z)) (x : X)
    (hcomp : IsGorensteinAt (f ≫ g) hfg x)
    (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    IsGorensteinAt g hg (f x) :=
  ((isGorensteinAt_comp_iff_of_flatAt f g hf hg hfg x hflat).mp hcomp).2

end AlgebraicGeometry.Scheme.Hom
