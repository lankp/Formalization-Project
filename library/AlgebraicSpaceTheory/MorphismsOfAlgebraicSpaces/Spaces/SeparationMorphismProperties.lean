/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparationMorphismProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper

/-!
# Separated, proper, universally closed and quasi-compact morphisms as morphism properties

Properties of morphisms of algebraic spaces over `S` as `CategoryTheory.MorphismProperty` on the
category `AlgebraicGeometry.AlgebraicSpaces`, with their stability under base change and
composition.

## Main definitions

* `AlgebraicGeometry.Space.quasiCompactProperty`, `AlgebraicGeometry.Space.separatedProperty`,
  `AlgebraicGeometry.Space.universallyClosedProperty`,
  `AlgebraicGeometry.Space.locallyOfFiniteTypeProperty`,
  `AlgebraicGeometry.Space.finiteTypeProperty`, `AlgebraicGeometry.Space.properProperty`.

## Main results

* `AlgebraicGeometry.Space.universallyClosed_pullback`: **Stacks 03IS**, base change of universally
  closed morphisms.
* `AlgebraicGeometry.Space.universallyClosed_comp`: **Stacks 03IU**, a composite of universally
  closed morphisms is universally closed.
* `AlgebraicGeometry.Space.finiteTypeProperty_isLocalAtTarget`,
  `AlgebraicGeometry.Space.properProperty_isLocalAtTarget`: being of finite type and being proper
  are local on the target if their conditions are.

## References

* [Stacks Project, Tag 03IS](https://stacks.math.columbia.edu/tag/03IS)
* [Stacks Project, Tag 03IU](https://stacks.math.columbia.edu/tag/03IU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03IS.** A base change of a universally closed morphism is universally closed. -/
@[stacks 03IS]
theorem universallyClosed_pullback {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Z ⟶ Y) (hf : UniversallyClosed B S hS f) :
    UniversallyClosed B S hS (pullback.fst g f) := by
  intro W hW k
  rw [← pullbackRightPullbackFstIso_hom_fst g f k]
  exact IsClosedMorphism.comp B S hS (hf W hW (k ≫ g)) (isClosedMorphism_of_isIso B S hS _)

/-- **Stacks 03IU**, for universally closed morphisms. A composite of universally closed morphisms
of algebraic spaces is universally closed. -/
@[stacks 03IU "universally closed"]
theorem universallyClosed_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : UniversallyClosed B S hS f)
    (hg : UniversallyClosed B S hS g) :
    UniversallyClosed B S hS (f ≫ g) := by
  intro T hT k
  rw [← pullbackLeftPullbackSndIso_inv_fst k g f]
  exact IsClosedMorphism.comp B S hS
    (IsClosedMorphism.comp B S hS (hg T hT k)
      (hf _ (isAlgebraicSpace_pullback B S hS k g hT hY hZ) (pullback.snd k g)))
    (isClosedMorphism_of_isIso B S hS _)

/-- Being quasi-compact, as a property of morphisms of algebraic spaces over `S`. -/
abbrev quasiCompactProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsQuasiCompact B S hS f.hom

/-- Being separated, as a property of morphisms of algebraic spaces over `S`. -/
abbrev separatedProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsSeparated B S hS f.hom

/-- Being universally closed, as a property of morphisms of algebraic spaces over `S`. -/
abbrev universallyClosedProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ UniversallyClosed B S hS f.hom

/-- Being locally of finite type, as a property of morphisms of algebraic spaces over `S`. -/
abbrev locallyOfFiniteTypeProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsLocallyOfFiniteType B S hS f.hom

/-- Being of finite type, as a property of morphisms of algebraic spaces over `S`. -/
abbrev finiteTypeProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsFiniteType B S hS f.hom

/-- Being proper, as a property of morphisms of algebraic spaces over `S`. -/
abbrev properProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsProper B S hS f.hom

/-- Being locally of finite type is stable under base change. -/
instance locallyOfFiniteTypeProperty_isStableUnderBaseChange :
    (locallyOfFiniteTypeProperty B S hS).IsStableUnderBaseChange :=
  isLocallyOfFiniteType_isStableUnderBaseChange B S hS

/-- Being separated is stable under base change. -/
instance separatedProperty_isStableUnderBaseChange :
    (separatedProperty B S hS).IsStableUnderBaseChange where
  of_isPullback sq hg := by
    have : (closedImmersionPresheafProperty B S hS).IsStableUnderBaseChange :=
      isClosedImmersion_isStableUnderBaseChange B S hS
    have : (closedImmersionPresheafProperty B S hS).RespectsIso :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.IsStableUnderBaseChange.diagonal
      (P := closedImmersionPresheafProperty B S hS)).of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS sq) hg

/-- Being universally closed is stable under base change. -/
instance universallyClosedProperty_isStableUnderBaseChange :
    (universallyClosedProperty B S hS).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ _ g _ g'} sq hg :=
    (universallyClosed_iff_universally_isClosedMorphism B S hS g').mpr
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq
        ((universallyClosed_iff_universally_isClosedMorphism B S hS g).mp hg))

/-- Being closed is stable under composition. -/
instance isClosedMorphismProperty_isStableUnderComposition :
    (isClosedMorphismProperty B S hS).IsStableUnderComposition where
  comp_mem _ _ hf hg := IsClosedMorphism.comp B S hS hg hf

/-- Being universally closed is stable under composition. -/
instance universallyClosedProperty_isStableUnderComposition :
    (universallyClosedProperty B S hS).IsStableUnderComposition where
  comp_mem {_ Y Z} f g hf hg :=
    universallyClosed_comp B S hS Y.property Z.property f.hom g.hom hf hg

/-- Being quasi-compact is stable under composition. -/
instance quasiCompactProperty_isStableUnderComposition :
    (quasiCompactProperty B S hS).IsStableUnderComposition where
  comp_mem {_ Y Z} f g hf hg :=
    isQuasiCompact_comp B S hS Y.property Z.property f.hom g.hom hf hg

/-- Being of finite type is being locally of finite type and quasi-compact. -/
theorem finiteTypeProperty_eq_inf :
    finiteTypeProperty B S hS =
      locallyOfFiniteTypeProperty B S hS ⊓ quasiCompactProperty B S hS := rfl

/-- Being proper is being separated, of finite type and universally closed. -/
theorem properProperty_eq_inf :
    properProperty B S hS =
      separatedProperty B S hS ⊓
        (finiteTypeProperty B S hS ⊓ universallyClosedProperty B S hS) := rfl

/-- Being of finite type is local on the target for a precoverage if being locally of finite type
and being quasi-compact are. -/
theorem finiteTypeProperty_isLocalAtTarget {K : Precoverage (AlgebraicSpaces B S hS)}
    (hlft : (locallyOfFiniteTypeProperty B S hS).IsLocalAtTarget K)
    (hqc : (quasiCompactProperty B S hS).IsLocalAtTarget K) :
    (finiteTypeProperty B S hS).IsLocalAtTarget K := by
  rw [finiteTypeProperty_eq_inf]
  exact MorphismProperty.IsLocalAtTarget.inf _ _

/-- Being proper is local on the target for a precoverage if being separated, being of finite type
and being universally closed are. -/
theorem properProperty_isLocalAtTarget {K : Precoverage (AlgebraicSpaces B S hS)}
    (hsep : (separatedProperty B S hS).IsLocalAtTarget K)
    (hft : (finiteTypeProperty B S hS).IsLocalAtTarget K)
    (huc : (universallyClosedProperty B S hS).IsLocalAtTarget K) :
    (properProperty B S hS).IsLocalAtTarget K := by
  rw [properProperty_eq_inf]
  exact MorphismProperty.IsLocalAtTarget.inf _ _

end AlgebraicGeometry.Space

end
