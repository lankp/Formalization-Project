/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/FromLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import SchemeTheory.Descent.EtaleLocal.Defs

/-!
# Properties that are étale local on the source and preserved by étale postcomposition

## Main results

* `AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff`: a family is an étale covering if and only
  if its members are étale and jointly surjective.
* `AlgebraicGeometry.respectsLeft_etale_of_isLocalAtSource`: a property that is étale local on the
  source is preserved by precomposition with étale morphisms.
* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource`: with base change and
  postcomposition with étale morphisms, it is étale local on source and target.
* `AlgebraicGeometry.smooth_isEtaleLocalOnSourceAndTarget`: the case of smooth morphisms.

## References

* [Stacks Project, Tag 04QV](https://stacks.math.columbia.edu/tag/04QV)
* [Stacks Project, Tag 04R2](https://stacks.math.columbia.edu/tag/04R2)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- A family of morphisms of schemes is an étale covering if and only if it is jointly surjective
and its members are étale. -/
theorem ofArrows_mem_etalePrecoverage_iff {S : Scheme.{u}} {ι : Type*} {X : ι → Scheme.{u}}
    {f : ∀ i, X i ⟶ S} :
    Presieve.ofArrows X f ∈ Scheme.etalePrecoverage S ↔
      (∀ x, ∃ i, x ∈ Set.range (f i)) ∧ ∀ i, Etale (f i) :=
  Scheme.ofArrows_mem_precoverage_iff _

namespace EtalePrecoverage

/-- The schemes of the family that consists of a morphism `a : X' ⟶ X` and the identity of `X`. -/
private def withId {X' X : Scheme.{u}} (_a : X' ⟶ X) : Bool → Scheme.{u}
  | true => X'
  | false => X

/-- The family that consists of a morphism `a : X' ⟶ X` and the identity of `X`. -/
private def withIdMap {X' X : Scheme.{u}} (a : X' ⟶ X) : ∀ b, withId a b ⟶ X
  | true => a
  | false => 𝟙 X

/-- A morphism with a property `Q` that holds for identities, together with the identity, is a
covering for `Q`. -/
private theorem withIdMap_mem {Q : MorphismProperty Scheme.{u}}
    (hid : ∀ X : Scheme.{u}, Q (𝟙 X)) {X' X : Scheme.{u}} (a : X' ⟶ X) (ha : Q a) :
    Presieve.ofArrows (withId a) (withIdMap a) ∈ Scheme.precoverage Q X :=
  (Scheme.ofArrows_mem_precoverage_iff Q).mpr
    ⟨fun x ↦ ⟨false, show x ∈ Set.range (𝟙 X : X ⟶ X).base by simp⟩, by
      rintro (_ | _)
      · exact hid X
      · exact ha⟩

end EtalePrecoverage

/-- A property that is local on the source for the coverings by morphisms with `Q` is preserved by
precomposition with morphisms with `Q`, if identities have `Q`. -/
private theorem respectsLeft_of_isLocalAtSource (P Q : MorphismProperty Scheme.{u})
    (hP : P.IsLocalAtSource (Scheme.precoverage Q)) (hid : ∀ X : Scheme.{u}, Q (𝟙 X))
    {X' X Y : Scheme.{u}} (a : X' ⟶ X) (ha : Q a) (f : X ⟶ Y) (hf : P f) : P (a ≫ f) :=
  have := hP
  MorphismProperty.IsLocalAtSource.comp (EtalePrecoverage.withIdMap_mem hid a ha) a ⟨true⟩ hf

/-- A property of morphisms of schemes that is étale local on the source is preserved by
precomposition with étale morphisms. -/
theorem respectsLeft_etale_of_isLocalAtSource (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage] :
    P.RespectsLeft (@Etale : MorphismProperty Scheme.{u}) where
  precomp a ha _f hf :=
    respectsLeft_of_isLocalAtSource P @Etale ‹_› (fun _ ↦ inferInstance) a ha _ hf

namespace IsEtaleLocalOnSourceAndTarget

/-- A property that is étale local on the source, stable under base change and preserved by
postcomposition with étale morphisms is étale local on source and target. -/
theorem of_isLocalAtSource (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsStableUnderBaseChange]
    [P.RespectsRight (@Etale : MorphismProperty Scheme.{u})] :
    IsEtaleLocalOnSourceAndTarget P where
  precomp := respectsLeft_etale_of_isLocalAtSource P
  pullbackSnd_of_etale f hf g _ := MorphismProperty.pullback_snd f g hf
  iff_forall_exists_etale_neighborhood {X Y} f := by
    classical
    refine ⟨fun hf x ↦ ⟨X, Y, 𝟙 X, 𝟙 Y, f, x, inferInstance, inferInstance, by simp, by simp,
      hf⟩, fun h ↦ ?_⟩
    choose U V a b k u ha hb hu hcomm hP using h
    refine MorphismProperty.IsLocalAtSource.of_forall_comp
      (ofArrows_mem_etalePrecoverage_iff.mpr ⟨fun x ↦ ⟨x, u x, hu x⟩, ha⟩) ?_
    rintro W g ⟨x⟩
    rw [← hcomm x]
    exact MorphismProperty.RespectsRight.postcomp (Q := @Etale) (b x) (hb x) (k x) (hP x)

end IsEtaleLocalOnSourceAndTarget

/-- Smoothness is preserved by postcomposition with étale morphisms. -/
theorem Smooth.respectsRight_etale :
    MorphismProperty.RespectsRight (@Smooth : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) where
  postcomp i hi f hf := by
    let : Etale i := hi
    let : Smooth f := hf
    exact inferInstance

/-- If smoothness is étale local on the source, then it is étale local on source and target. -/
theorem smooth_isEtaleLocalOnSourceAndTarget
    [MorphismProperty.IsLocalAtSource (@Smooth : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage] :
    IsEtaleLocalOnSourceAndTarget (@Smooth : MorphismProperty Scheme.{u}) :=
  let := Smooth.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

end AlgebraicGeometry
