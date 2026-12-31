/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/ChowStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowTwist
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.IsoOverOpen
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.MorphismsOfSchemes.Support.Specialization

/-!
# Coherence of higher direct images along proper morphisms

Let `f : X ⟶ S` be proper with `S` locally Noetherian and `F` a coherent module on `X`.  Then all
`Rⁱ f_* F` are coherent.  If `S` is affine, then `Hⁱ(X, F)` is a finite module over the functions on
`S`.

For an integral closed subscheme `Z` of `X` let `M` be the invertible module on a modification
`π : Y ⟶ Z` from Chow's lemma and Serre vanishing.  Since `π` is an isomorphism over a dense open,
`π_* M` has support `Z` and a simple stalk at the generic point, and the criterion of
`ProperCoherenceWitness.Basic` applies.

## Main results

* `AlgebraicGeometry.ProperCoherenceWitness.exists_genericCoherentWitness`: the module on `Z`.
* `AlgebraicGeometry.ProperCoherenceWitness.isCoherent_higherDirectImage`: **coherence of higher
  direct images**.
* `AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology`: **finiteness of cohomology**.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YI, 02O5, 02O6
* [EGA III, 3.2.3]

## Tags

coherent sheaf, proper morphism, higher direct image
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open AlgebraicGeometry
open DCAG.Ample
open DCAG.Cohomology.AffineBase
open DCAG.AlgebraicGeometry.IsoOverOpen DCAG.AlgebraicGeometry.ProperCohomologyFinite

universe u

namespace AlgebraicGeometry.ProperCoherenceWitness

open AlgebraicGeometry.ProperCoherentImage

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Generic points -/

/-- The generic point of an integral scheme lies in every dense open. -/
theorem genericPoint_mem_of_dense {Z : Scheme.{u}} [IsIntegral Z] {U : Z.Opens}
    (hU : Dense (U : Set Z)) : genericPoint Z ∈ U := by
  refine ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr ?_
  simpa using hU.nonempty

/-! ### The stalk at the generic point -/

variable {X Y Z : Scheme.{u}}

/-- Let `i : Z ⟶ X` be a closed immersion with `Z` integral.  The generic point of its image is the
image of the generic point of `Z`. -/
private theorem eq_base_genericPoint_of_isGenericPoint {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] {ξ : X} (hξ : IsGenericPoint ξ (Set.range i.base)) :
    ξ = i.base (genericPoint Z) := by
  have h := (genericPoint_spec Z).image i.continuous
  rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
  exact hξ.eq h

/-- Let `i : Z ⟶ X` be a closed immersion with `Z` integral, `π : Y ⟶ Z` an isomorphism over a dense
open, and `M` invertible on `Y`.  Then the stalk of `(π ≫ i)_* M` at the generic point of `Z` has
length one. -/
theorem length_stalk_pushforward_chowTwist (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (π : Y ⟶ Z) (U : Z.Opens) (hU : Dense (U : Set Z)) [IsIso (π ∣_ U)] (M : Y.Modules)
    [IsInvertibleModule Y M] {ξ : X} (hξ : IsGenericPoint ξ (Set.range i.base)) :
    Module.length (X.presheaf.stalk ξ)
      (((Scheme.Modules.pushforward (π ≫ i)).obj M).presheaf.stalk ξ) = 1 := by
  have hζU : genericPoint Z ∈ U := genericPoint_mem_of_dense hU
  obtain ⟨y, hy, hπy⟩ := exists_mem_preimage π U hζU
  have hξeq := eq_base_genericPoint_of_isGenericPoint i hξ
  have hpt : (π ≫ i).base y = ξ := by rw [hξeq, ← hπy, Scheme.Hom.comp_apply]
  have hlen := length_stalk_pushforward_comp i i.isClosedEmbedding.isInducing π U M hy
  rw [hpt] at hlen
  rw [hlen]
  have hinvAG : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj
      Y.ringCatSheaf.property M := ‹IsInvertibleModule Y M›
  obtain ⟨e⟩ := DCAG.Divisors.nonempty_stalk_linearEquiv_of_isInvertible M y
  have hisoy : IsIso (π.stalkMap y) := isIso_stalkMap π U hy
  have hfieldZ : IsField (Z.presheaf.stalk (π.base y)) := by
    rw [hπy]
    exact Field.toIsField _
  have hfield : IsField (Y.presheaf.stalk y) :=
    MulEquiv.isField hfieldZ ((asIso (π.stalkMap y)).commRingCatIsoToRingEquiv).symm.toMulEquiv
  rw [e.length_eq, Module.length_eq_one_iff, isSimpleModule_self_iff_isUnit]
  exact ⟨⟨hfield.exists_pair_ne⟩, fun _ hx ↦ isUnit_iff_exists_inv.mpr (hfield.mul_inv_cancel hx)⟩

/-- In the same situation let `π_* M` be quasi-coherent.  Then the support of `(π ≫ i)_* M` is the
image of `i`. -/
theorem supp_pushforward_chowTwist (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (π : Y ⟶ Z) (U : Z.Opens) (hU : Dense (U : Set Z)) [IsIso (π ∣_ U)] (M : Y.Modules)
    [IsInvertibleModule Y M] [((Scheme.Modules.pushforward π).obj M).IsQuasicoherent] {ξ : X}
    (hξ : IsGenericPoint ξ (Set.range i.base)) :
    SheafOfModules.supp ((Scheme.Modules.pushforward (π ≫ i)).obj M) = Set.range i.base := by
  have hsuppeq : SheafOfModules.supp
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pushforward π).obj M)) =
      SheafOfModules.supp ((Scheme.Modules.pushforward (π ≫ i)).obj M) :=
    SheafOfModules.supp_eq_of_iso ((Scheme.Modules.pushforwardComp π i).app M)
  have hmem : ξ ∈ SheafOfModules.supp ((Scheme.Modules.pushforward (π ≫ i)).obj M) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk _ ξ).mpr <| @IsSimpleModule.nontrivial _ _ _ _ _
      (Module.length_eq_one_iff.mp (length_stalk_pushforward_chowTwist i π U hU M hξ))
  have hstab : StableUnderSpecialization
      (SheafOfModules.supp ((Scheme.Modules.pushforward (π ≫ i)).obj M)) := by
    rw [← hsuppeq]
    exact Scheme.Modules.stableUnderSpecialization_supp X _
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · rw [← hsuppeq, AlgebraicGeometry.supp_pushforward_of_isClosedImmersion]
    exact Set.image_subset_range _ _
  · exact hstab (specializes_iff_mem_closure.mpr (hξ ▸ hx)) hmem

/-! ### Coherence and finiteness -/

/-- Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme, `i : Z ⟶ X` a closed
immersion with `Z` integral, and `ξ` the generic point of its image.  Then there is a coherent `G`
with support `Z`, whose stalk at `ξ` is annihilated by the maximal ideal and has length one, such
that all `Rᵖ f_* G` are coherent. -/
theorem exists_genericCoherentWitness {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    [IsLocallyNoetherian S] [IsProper f] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] {ξ : X} (hξ : IsGenericPoint ξ (Set.range i.base)) :
    ∃ G : X.Modules, SheafOfModules.IsCoherent G ∧ SheafOfModules.supp G = Set.range i.base ∧
      DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
      (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) G.val ξ
       Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
      ∀ q : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj G).IsCoherent := by
  have : IsNoetherian X := isNoetherian_of_isProper_of_isAffine f
  obtain ⟨Y, π, U, M, -, hU, _, _, _, _, hcoh⟩ := exists_chowTwist_forall_isCoherent f i
  have : ((Scheme.Modules.pushforward π).obj M).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_isCoherent _
  refine ⟨(Scheme.Modules.pushforward (π ≫ i)).obj M,
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i
      ((Scheme.Modules.pushforward π).obj M), supp_pushforward_chowTwist i π U hU M hξ, ?_,
    length_stalk_pushforward_chowTwist i π U hU M hξ, hcoh⟩
  rw [eq_base_genericPoint_of_isGenericPoint i hξ]
  exact DCAG.AlgebraicGeometry.ProperCoherenceWitnessStalk.stalkKilledByMaximalIdeal_pushforward
    i (genericPoint Z) (genericPoint_spec Z) ((Scheme.Modules.pushforward π).obj M)

/-- The higher direct images of coherent modules along proper morphisms to affine locally Noetherian
schemes are coherent. -/
theorem higherDirectImageIsCoherentOverAffineBase :
    HigherDirectImageIsCoherentOverAffineBase.{u} := fun _ _ f _ _ _ F hF p ↦
  isCoherent_higherDirectImage_of_genericWitness f
    (fun _ i _ _ _ hξ ↦ exists_genericCoherentWitness f i hξ) F hF p

/-- **Coherence of higher direct images.**  Let `f : X ⟶ S` be proper with `S` locally Noetherian,
and `F` a coherent module on `X`.  Then `Rⁱ f_* F` is coherent for all `i`. -/
@[stacks 02O5]
theorem isCoherent_higherDirectImage {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S]
    [IsProper f] (F : X.Modules) [F.IsCoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent :=
  isCoherent_higherDirectImage_of_isProper higherDirectImageIsCoherentOverAffineBase f F i

/-- **Finiteness of cohomology.**  Let `X` be proper over an affine locally Noetherian scheme `S`
and `F` a coherent module on `X`.  Then `Hⁱ(X, F)` is a finite module over `Γ(S, 𝒪_S)` for all `i`.
-/
@[stacks 02O6, ega "III 3.2.3"]
theorem moduleFinite_cohomology {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsAffine S]
    [IsLocallyNoetherian S] (F : X.Modules) [F.IsCoherent] (i : ℕ) :
    Module.Finite Γ(S, ⊤) ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections X).rightDerived i).obj F)) :=
  forall_isCoherent_rightDerivedPlus_iff_forall_moduleFinite_cohomology.1
    (fun _ _ g _ _ G _ j ↦ isCoherent_higherDirectImage g G j) X S f ‹_› ‹_› ‹_› F ‹_› i

end AlgebraicGeometry.ProperCoherenceWitness
