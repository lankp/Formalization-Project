/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ChowLemma.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace

/-!
# Chow's lemma: the statement and its descent

Chow's lemma ([Stacks, Tag 0202]) gives, for a separated morphism `X ⟶ S` of finite type over a
quasi-compact quasi-separated base, a proper surjective `X' ⟶ X` such that `X'` immerses into a
projective space over `S`. The conclusion passes to closed subschemes of `X` and is stable under
base change.

## Main definitions

* `AlgebraicGeometry.HasChowModification`: the conclusion of Chow's lemma for a morphism.

## Main results

* `AlgebraicGeometry.HasChowModification.of_isClosedImmersion`: descent along a closed immersion.
* `AlgebraicGeometry.HasChowModification.of_isPullback`: stability under base change.

## References

* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The conclusion of Chow's lemma for a morphism `f : X ⟶ S`: there are an `n`, a scheme `X'`, a
proper surjective morphism `π : X' ⟶ X` and an immersion `i : X' ⟶ ℙⁿ_S` such that the triangle over
`S` commutes. -/
def HasChowModification {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (X' : Scheme.{u}) (π : X' ⟶ X) (i : X' ⟶ ProjectiveSpace n S),
    IsProper π ∧ Surjective π ∧ IsImmersion i ∧ π ≫ f = i ≫ (ProjectiveSpace n S ↘ S)

/-- If `j : X ⟶ Y` is a closed immersion of schemes over `S` and Chow's lemma holds for `Y ⟶ S`,
then it holds for `X ⟶ S`. -/
theorem HasChowModification.of_isClosedImmersion {X Y S : Scheme.{u}} {j : X ⟶ Y} {g : Y ⟶ S}
    {f : X ⟶ S} [IsClosedImmersion j] (hf : j ≫ g = f) (hg : HasChowModification g) :
    HasChowModification f := by
  obtain ⟨n, Y', πY, iY, _, _, _, hCommutesY⟩ := hg
  refine ⟨n, pullback j πY, pullback.fst j πY, pullback.snd j πY ≫ iY, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · rw [← hf, pullback.condition_assoc, hCommutesY, Category.assoc]

/-- If Chow's lemma holds for `f`, it holds for every base change of `f`. -/
theorem HasChowModification.of_isPullback {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {p : X' ⟶ X} (hsq : IsPullback p f' f g) (hf : HasChowModification f) :
    HasChowModification f' := by
  obtain ⟨n, Y, π, i, _, _, himm, hcomm⟩ := hf
  have hYsq : IsPullback (pullback.fst π p) (pullback.snd π p) π p :=
    IsPullback.of_hasPullback π p
  have hs : IsPullback (pullback.snd π p ≫ f') (pullback.fst π p) g (π ≫ f) :=
    hYsq.flip.paste_horiz hsq.flip
  rw [hcomm] at hs
  have t : IsPullback (pullback.snd (ProjectiveSpace n S ↘ S) g)
      (pullback.fst (ProjectiveSpace n S ↘ S) g) g (ProjectiveSpace n S ↘ S) :=
    (IsPullback.of_hasPullback (ProjectiveSpace n S ↘ S) g).flip
  refine ⟨n, pullback π p, pullback.snd π p,
    t.lift (pullback.snd π p ≫ f') (pullback.fst π p ≫ i) (by rw [hs.w, Category.assoc]) ≫
      (ProjectiveSpace.baseChangeIso n g).hom, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · have : IsImmersion (t.lift (pullback.snd π p ≫ f') (pullback.fst π p ≫ i)
        (by rw [hs.w, Category.assoc])) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsImmersion)
        (IsPullback.of_right' hs t).flip himm
    infer_instance
  · rw [Category.assoc, ProjectiveSpace.baseChangeIso_hom_over, t.lift_fst]

/-- A quasi-compact scheme locally of finite type over the terminal scheme is Noetherian. -/
@[ega "IV 1.3.3" "special case"]
theorem isNoetherian_of_locallyOfFiniteType_terminal_from (T : Scheme.{u})
    [LocallyOfFiniteType (terminal.from T)] [QuasiCompact (terminal.from T)] :
    IsNoetherian T := by
  let e : (⊤_ Scheme.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).symm
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (⊤_ Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian e.hom
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (terminal.from T)
  have : CompactSpace (⊤_ Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace e.hom
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (terminal.from T)
  exact {}

/-- An empty scheme is locally of finite type over the terminal scheme. -/
lemma locallyOfFiniteType_terminal_from_of_isEmpty (Z : Scheme.{u}) [IsEmpty Z] :
    LocallyOfFiniteType (terminal.from Z) := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
  exact RingHom.FiniteType.of_surjective _ fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- An empty scheme is quasi-compact over the terminal scheme. -/
lemma quasiCompact_terminal_from_of_isEmpty (Z : Scheme.{u}) [IsEmpty Z] :
    QuasiCompact (terminal.from Z) :=
  (compactSpace_iff_quasiCompact Z).mp inferInstance

end AlgebraicGeometry
