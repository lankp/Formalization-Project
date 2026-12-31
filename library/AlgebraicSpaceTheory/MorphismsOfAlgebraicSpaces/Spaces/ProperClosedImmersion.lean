/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Closed immersions of algebraic spaces are proper

## Main results

* `AlgebraicGeometry.Space.mono_of_isClosedImmersion`: a closed immersion is a monomorphism.
* `AlgebraicGeometry.Space.isSeparated_of_isClosedImmersion`: a closed immersion is separated.
* `AlgebraicGeometry.Space.isFiniteType_of_isClosedImmersion`: a closed immersion is of finite type.
* `AlgebraicGeometry.Space.universallyClosed_of_presheafIsClosedMap`: a morphism whose represented
  base changes are closed is universally closed.
* `AlgebraicGeometry.Space.isProper_of_isClosedImmersion`: a closed immersion is proper.

## References

* [Stacks Project, Tag 04CH](https://stacks.math.columbia.edu/tag/04CH)
* [Stacks Project, Tag 04XZ](https://stacks.math.columbia.edu/tag/04XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### A closed immersion is separated -/

/-- A morphism of the big fppf site of `S` is a monomorphism if it is a closed immersion of schemes.
-/
theorem inverseImage_isClosedImmersion_le_monomorphisms :
    MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) ≤
      MorphismProperty.monomorphisms (BigFppfOver B S hS) := by
  intro U V h hh
  have : _root_.AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map h) := hh
  exact (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map h)))

/-- A closed immersion of algebraic spaces over `S` is a monomorphism of presheaves. -/
theorem mono_of_isClosedImmersion (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) : Mono f :=
  MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
    (MorphismProperty.relative_monotone
      (inverseImage_isClosedImmersion_le_monomorphisms B S hS) _ hf)

/-- **Stacks 04CH.** A closed immersion of algebraic spaces over `S` is separated. -/
@[stacks 04CH]
theorem isSeparated_of_isClosedImmersion (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    IsSeparated B S hS f := by
  have hmono : Mono f := mono_of_isClosedImmersion B S hS f hf
  have hC₁ : MorphismProperty.ContainsIdentities
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have hC₂ : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) :=
    _root_.AlgebraicGeometry.IsClosedImmersion.respectsIso
  have hI₁ : MorphismProperty.ContainsIdentities
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS)
  have hI₂ : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
  exact MorphismProperty.presheaf_of_isIso _ (pullback.diagonal f)

/-! ### A closed immersion is of finite type -/

/-- If every closed immersion of schemes has the property `P`, then so do the represented base
changes of a closed immersion of algebraic spaces. -/
private theorem presheaf_inverseImage_of_isClosedImmersion {P : MorphismProperty Scheme.{u}}
    (hP : (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) ≤ P)
    (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf f :=
  MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS) hP) _ hf

/-- A closed immersion of algebraic spaces over `S` is locally of finite type. -/
theorem isLocallyOfFiniteType_of_isClosedImmersion (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f) :
    IsLocallyOfFiniteType B S hS f :=
  presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType B S hS f
    (presheaf_inverseImage_of_isClosedImmersion B S hS
      (P := @LocallyOfFiniteType.{u}) (fun _ _ _ _ ↦ inferInstance) f hf)

/-- A closed immersion of algebraic spaces over `S` is of finite type. -/
theorem isFiniteType_of_isClosedImmersion (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    IsFiniteType B S hS f :=
  ⟨isLocallyOfFiniteType_of_isClosedImmersion B S hS f hf,
    isQuasiCompact_of_isClosedImmersion' B S hS hf⟩

/-! ### A closed immersion is universally closed -/

/-- A morphism of algebraic spaces over `S` whose represented base changes are closed maps is
universally closed. -/
theorem universallyClosed_of_presheafIsClosedMap
    (_hX : IsAlgebraicSpace B S hS X) (_hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : (MorphismProperty.inverseImage
      (topologically @IsClosedMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    UniversallyClosed B S hS f :=
  fun _ _ g ↦ isClosedMap_pointsMap_pullback_fst_of_presheafIsClosedMap B S hS f hf g

/-- A closed immersion of algebraic spaces over `S` is universally closed. -/
theorem universallyClosed_of_isClosedImmersion
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f) :
    UniversallyClosed B S hS f :=
  universallyClosed_of_presheafIsClosedMap B S hS hX hY f
    (presheaf_inverseImage_of_isClosedImmersion B S hS
      (P := topologically @IsClosedMap) (fun _ _ _ h ↦ h.isClosedEmbedding.isClosedMap) f hf)

/-! ### Properness -/

/-- **Stacks 04XZ.** A closed immersion of algebraic spaces over `S` is proper. -/
@[stacks 04XZ]
theorem isProper_of_isClosedImmersion
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    IsProper B S hS f :=
  IsProper.mk' B S hS (isSeparated_of_isClosedImmersion B S hS f hf)
    (isFiniteType_of_isClosedImmersion B S hS f hf)
    (universallyClosed_of_isClosedImmersion B S hS hX hY f hf)

end AlgebraicGeometry.Space

end

