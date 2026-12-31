/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/ChowTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleTwistAcyclicity.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.LocallyProjectiveCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.LerayCollapse
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.ChowProjective
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.CompositionPermanence

/-!
# Coherent modules on closed subschemes from Chow's lemma

Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme and `Z` a closed subscheme of
`X`.  By Chow's lemma there is a projective `π : Y ⟶ Z`, an isomorphism over a dense open, with `Y`
projective over `S`.  By Serre vanishing there is an invertible `M` on `Y` without higher direct
images along `π`.  Hence `Rᵖ f_* (π_* M)` is the `p`th higher direct image of `M` on `S`, which is
coherent.

## Main results

* `AlgebraicGeometry.ProperCoherenceWitness.exists_isRelativelyAmple_of_isProjectiveMorphism`:
  projective morphisms have relatively ample modules.
* `AlgebraicGeometry.ProperCoherenceWitness.exists_chowTwist_forall_isCoherent`: the module `M`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0200, 02O1, 02O4, 02O5, 0C4L
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.Ample DCAG.RelativeVeryAmple DCAG.AmpleProjectiveImmersion
open DCAG.AlgebraicGeometry.ClosedImmersionRelativeLeray (
  forall_isCoherent_rightDerived_pushforward_iff)
open DCAG.AlgebraicGeometry.ProperCoherenceWitnessLeray (
  forall_isCoherent_rightDerived_pushforward_pushforward_of_isZero isCoherentPlus_of_isCoherent)
open DCAG.AlgebraicGeometry.AmpleTwistAcyclicity (
  exists_isZero_rightDerivedPlus_pushforward_tensorPowModule)

universe u

namespace AlgebraicGeometry.ProperCoherenceWitness

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Ample modules for projective morphisms -/

/-- A projective morphism `h : Y ⟶ S` to an affine scheme has an invertible module on `Y` that is
ample relative to `h`: the restriction of `𝒪(1)`. -/
theorem exists_isRelativelyAmple_of_isProjectiveMorphism {Y S : Scheme.{u}}
    [IsAffine S] (h : Y ⟶ S) (hh : IsProjectiveMorphism h) :
    ∃ L : Y.Modules, ∃ hL : IsInvertibleModule Y L,
      letI : IsInvertibleModule Y L := hL
      DCAG.RelativeAmple.IsRelativelyAmple h L := by
  obtain ⟨n, ι, hι, hcomm⟩ := hh
  have hci : IsClosedImmersion ι := hι
  have hProper : IsProper h := isProper_of_isProjectiveMorphism h ⟨n, ι, hι, hcomm⟩
  refine ⟨(Scheme.Modules.pullback ι).obj (projectiveSpaceTwistingSheaf n S), inferInstance, ?_⟩
  exact DCAG.ProjectiveSpace.isRelativelyAmple_of_exists_hasImmersionTwistOver h _
    inferInstance ⟨1, le_rfl, n, ι, inferInstance, hcomm, ⟨tensorPowModuleOneIso Y _⟩⟩

/-! ### The module on the modification -/

/-- Let `π : Y ⟶ Z` be proper with `Z` Noetherian and `L` ample relative to `π`.  Then `Y` has a
coherent invertible module, all of whose higher direct images along `π` in positive degrees are
zero. -/
theorem exists_isInvertibleModule_isZero_rightDerived {Y Z : Scheme.{u}} (π : Y ⟶ Z)
    [IsNoetherian Z] [IsProper π] (L : Y.Modules) [IsInvertibleModule Y L]
    (hL : DCAG.RelativeAmple.IsRelativelyAmple π L) :
    ∃ M : Y.Modules, IsInvertibleModule Y M ∧ M.IsCoherent ∧ ∀ p : ℕ, 0 < p →
      IsZero (((Scheme.Modules.pushforward π).rightDerivedPlus (p : ℤ)).obj M) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have : (unitModule Y).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
  obtain ⟨n, hn⟩ :=
    exists_isZero_rightDerivedPlus_pushforward_tensorPowModule π (unitModule Y) L hL
  have : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (tensorPowModule Y L (n : ℤ)) := isInvertibleModule_tensorPowModule Y L (n : ℤ)
  exact ⟨DCAG.RelativeVeryAmple.tensorModules Y (unitModule Y) (tensorPowModule Y L (n : ℤ)),
    DCAG.AmplePullbackPart1.isInvertibleModule_tensorModules Y (unitModule Y)
      (tensorPowModule Y L (n : ℤ)),
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible Y (unitModule Y)
      (tensorPowModule Y L (n : ℤ)), fun p hp ↦ hn n p le_rfl hp⟩

/-- Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme and `i : Z ⟶ X` a closed
immersion. Then there are a surjective `π : Y ⟶ Z`, which is an isomorphism over a dense open, and a
coherent invertible `𝒪_Y`-module `M`, such that `π_* M` and all higher direct images of
`(π ≫ i)_* M` along `f` are coherent. -/
theorem exists_chowTwist_forall_isCoherent {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    [IsLocallyNoetherian S] [IsProper f] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Z) (U : Z.Opens) (M : Y.Modules),
      Surjective π ∧ Dense (U : Set Z) ∧ IsIso (π ∣_ U) ∧
        IsInvertibleModule Y M ∧ M.IsCoherent ∧
        ((Scheme.Modules.pushforward π).obj M).IsCoherent ∧
        ∀ q : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj
          ((Scheme.Modules.pushforward (π ≫ i)).obj M)).IsCoherent := by
  obtain ⟨Y, π, U, _, hsurj, hπ, hcomp, hdense, hiso⟩ :=
    ProperCoherentImage.exists_isProjectiveMorphism_chowModification_subscheme f i
  have : IsNoetherian Z := ProperCoherentImage.isNoetherian_of_isProper_of_isAffine (i ≫ f)
  obtain ⟨L, _, hL⟩ := exists_isRelativelyAmple_of_isProjectiveMorphism (π ≫ i ≫ f) hcomp
  obtain ⟨M, hMinv, hM, hzero⟩ := exists_isInvertibleModule_isZero_rightDerived π L
    (DCAG.RelativeAmpleCompositionPermanence.isRelativelyAmple_of_comp π (i ≫ f) L hL inferInstance)
  refine ⟨Y, π, U, M, hsurj, hdense, hiso, hMinv, hM, ?_, fun q ↦ ?_⟩
  · have := LocallyProjectiveCoherentImage.isCoherent_rightDerived_of_isProjectiveMorphism π hπ M
      hM 0
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := Z.ringCatSheaf)
      (DCAG.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroObjIso π M).symm
  · exact isCoherentPlus_of_isCoherent f _ q ((forall_isCoherent_rightDerived_pushforward_iff i f
      ((Scheme.Modules.pushforward π).obj M)).2
      (forall_isCoherent_rightDerived_pushforward_pushforward_of_isZero π (i ≫ f) M
        (fun m hm ↦ (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff _ m _).2 (hzero m hm))
        (LocallyProjectiveCoherentImage.isCoherent_rightDerived_of_isProjectiveMorphism
          (π ≫ i ≫ f) hcomp M hM)) q)

end AlgebraicGeometry.ProperCoherenceWitness
