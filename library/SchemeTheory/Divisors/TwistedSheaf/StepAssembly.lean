/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/StepAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.TwistedSheaf.EmbeddedPointStep
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist

/-!
# The first difference of the Euler characteristic of twists on a proper scheme

Let `X` be proper over a field and `𝓛ᵢ` invertible sheaves on `X`.

## Main results

* `AlgebraicGeometry.isTwistDifferenceStep_of_supp_eq_univ`: on a scheme without embedded points,
  the first difference of `χ` for a coherent sheaf of full support comes from sheaves of smaller
  support.
* `AlgebraicGeometry.isTwistDifferenceStep_hasNoEmbeddedAssociatedPoints`: the same on every `X`
  for coherent sheaves without embedded associated points.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
* [Stacks Project, Tag 02OZ](https://stacks.math.columbia.edu/tag/02OZ)
* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### An invariance lemma -/

/-- Inside a subset equal to the whole space, relative nowhere density is nowhere density. -/
theorem isNowhereDense_preimage_val_of_eq_univ {Y : Type*} [TopologicalSpace Y] {S T : Set Y}
    (hS : S = Set.univ) (hT : IsNowhereDense T) :
    IsNowhereDense ((Subtype.val : ↥S → Y) ⁻¹' T) := by
  subst hS
  have himage : (Subtype.val : ↥(Set.univ : Set Y) → Y) ⁻¹' T =
      (Homeomorph.Set.univ Y).symm '' T :=
    Set.ext fun a ↦ ⟨fun ha ↦ ⟨(a : Y), ha, rfl⟩, fun ⟨_, hb, hba⟩ ↦ hba ▸ hb⟩
  rw [himage, Homeomorph.isNowhereDense_image_iff]
  exact hT

/-! ### The step on a scheme without embedded points -/

section SuppUniv

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The inductive step `IsTwistDifferenceStep` on a scheme without embedded points, for a coherent
sheaf of full support without embedded associated points. -/
theorem isTwistDifferenceStep_of_supp_eq_univ_of_hasNoEmbeddedAssociatedPoints [IsProper f]
    (hX : HasNoEmbeddedPoints X) :
    IsTwistDifferenceStep k f L (fun G ↦ _root_.SheafOfModules.supp G = Set.univ ∧
      HasNoEmbeddedAssociatedPoints G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  intro G hG hP hG0 i
  obtain ⟨hsupp, hemb⟩ := hP
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints X hX (L i)
  obtain ⟨S, T, hS, hT, cS1, cS2, cS3, cT1, cT2, cT3, ⟨eS⟩, ⟨eT⟩, ⟨e01⟩, ndS, ndT, -, -⟩ :=
    exists_differenceSequences_of_supp_eq_univ k f (L i) G hG hG0 hemb hsupp s hs
  refine ⟨T.X₃, S.X₃, cT3, cS3, ?_, ?_, ?_, ?_, fun n ↦
    eulerCharacteristic_twistedSheaf_update_sub_eq_of_differenceSequences k f L G hG i
      hS hT cS1 cS2 cS3 cT1 cT2 cT3 eS eT e01 n⟩
  · exact hsupp ▸ Set.subset_univ _
  · exact isNowhereDense_preimage_val_of_eq_univ hsupp ndT
  · exact hsupp ▸ Set.subset_univ _
  · exact isNowhereDense_preimage_val_of_eq_univ hsupp ndS

/-- The inductive step `IsTwistDifferenceStep` on a scheme without embedded points, for a coherent
sheaf of full support. -/
theorem isTwistDifferenceStep_of_supp_eq_univ [IsProper f]
    (hX : HasNoEmbeddedPoints X) :
    IsTwistDifferenceStep k f L
      (fun G ↦ _root_.SheafOfModules.supp G = Set.univ) :=
  isTwistDifferenceStep_of_hasNoEmbeddedAssociatedPoints k f L
    (fun _ _ hAB hB ↦ hAB.trans hB)
    (isTwistDifferenceStep_of_supp_eq_univ_of_hasNoEmbeddedAssociatedPoints k f L hX)

end SuppUniv

/-! ### The step on an arbitrary proper scheme -/

section Assembly

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- Let `ι` be a closed immersion and `𝒢'` a sheaf with `Supp ι_* 𝒢' = Supp 𝒢`. If `ℋ` is supported
on a nowhere dense part of `Supp 𝒢'`, then `ι_* ℋ` is supported on a nowhere dense part of
`Supp 𝒢`. -/
private theorem supp_pushforward_subset_and_isNowhereDense {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsClosedImmersion ι] {G : X.Modules} {G' H : Z.Modules}
    (hG : _root_.SheafOfModules.supp ((Scheme.Modules.pushforward ι).obj G') =
      _root_.SheafOfModules.supp G)
    (hs : _root_.SheafOfModules.supp H ⊆ _root_.SheafOfModules.supp G')
    (hnd : IsNowhereDense ((Subtype.val : ↥(_root_.SheafOfModules.supp G') → _) ⁻¹'
      _root_.SheafOfModules.supp H)) :
    _root_.SheafOfModules.supp ((Scheme.Modules.pushforward ι).obj H) ⊆
        _root_.SheafOfModules.supp G ∧
      IsNowhereDense ((Subtype.val : ↥(_root_.SheafOfModules.supp G) → _) ⁻¹'
        _root_.SheafOfModules.supp ((Scheme.Modules.pushforward ι).obj H)) := by
  refine ⟨?_, isNowhereDense_preimage_val_congr hG
    ((isNowhereDense_preimage_val_supp_pushforward_iff _ G' H).mpr hnd)⟩
  rw [supp_pushforward_of_isClosedImmersion]
  exact (Set.image_mono hs).trans
    ((supp_pushforward_of_isClosedImmersion _ G').symm.trans hG).subset

/-- Let `ι : Z ⟶ X` be a closed immersion and `𝒢 ≅ ι_* 𝒢'`. The inductive step for `𝒢'` and the
restrictions of the `𝓛ᵢ` to `Z` implies that for `𝒢`. -/
private theorem isTwistDifferenceStep_of_iso_pushforward [IsProper f] {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsClosedImmersion ι] [∀ j, DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback ι).obj (L j))]
    {G : X.Modules} {G' : Z.Modules} (hG' : SheafOfModules.IsCoherent G')
    (e : (Scheme.Modules.pushforward ι).obj G' ≅ G)
    (h : IsTwistDifferenceStep k (ι ≫ f) (fun j ↦ (Scheme.Modules.pullback ι).obj (L j))
      (fun N ↦ N = G')) :
    IsTwistDifferenceStep k f L (fun N ↦ N = G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rintro _ hG rfl hG0 i
  have hsupp := _root_.SheafOfModules.supp_eq_of_iso e
  have hdim : natDimSupp ((Scheme.Modules.pushforward ι).obj G') = natDimSupp _ :=
    congrArg (fun S : Set X ↦ ((topologicalKrullDim S).unbotD 0).toNat) hsupp
  obtain ⟨G₁, G₂, c₁, c₂, hs₁, hnd₁, hs₂, hnd₂, hid⟩ := h G' hG' rfl
    (((natDimSupp_pushforward_of_isClosedImmersion ι G').symm.trans hdim).trans_ne hG0) i
  have h₁ := supp_pushforward_subset_and_isNowhereDense ι hsupp hs₁ hnd₁
  have h₂ := supp_pushforward_subset_and_isNowhereDense ι hsupp hs₂ hnd₂
  refine ⟨(Scheme.Modules.pushforward ι).obj G₁, (Scheme.Modules.pushforward ι).obj G₂,
    isCoherent_pushforward_of_isClosedImmersion ι G₁,
    isCoherent_pushforward_of_isClosedImmersion ι G₂, h₁.1, h₁.2, h₂.1, h₂.2, fun n ↦ ?_⟩
  have key (m : Fin r → ℤ) := (eulerCharacteristic_twistedSheaf_eq_of_iso k f L hG
    (isCoherent_pushforward_of_isClosedImmersion ι G') e.symm m).trans
      (eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k ι f L G' m _
        (@twistedSheaf_isCoherent _ r G' _ _ hG' m))
  rw [key, key,
    eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k ι f L G₁ n _
      (@twistedSheaf_isCoherent _ r G₁ _ _ c₁ n),
    eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k ι f L G₂ n _
      (@twistedSheaf_isCoherent _ r G₂ _ _ c₂ n)]
  exact hid n

/-- The inductive step `IsTwistDifferenceStep` for a coherent sheaf without embedded associated
points, on a scheme proper over a field. -/
theorem isTwistDifferenceStep_hasNoEmbeddedAssociatedPoints [IsProper f] :
    IsTwistDifferenceStep k f L HasNoEmbeddedAssociatedPoints := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  intro G hG hemb hG0 i
  have : G.IsCoherent := hG
  let ι := (annihilatorIdeal G).subschemeι
  obtain ⟨hZ, G', hG', hsupp, ⟨e⟩⟩ :=
    exists_isCoherent_pushforward_iso_of_hasNoEmbeddedAssociatedPoints G hemb
  have (j : Fin r) : DCAG.SheafOfModules.IsInvertible (annihilatorIdeal G).subscheme.presheaf
      (annihilatorIdeal G).subscheme.ringCatSheaf.2 ((Scheme.Modules.pullback ι).obj (L j)) :=
    SheafOfModules.isInvertible_pullback ι (L j)
  exact isTwistDifferenceStep_of_iso_pushforward k f L ι hG' e
    (fun N hN hNG ↦ isTwistDifferenceStep_of_supp_eq_univ k (ι ≫ f)
      (fun j ↦ (Scheme.Modules.pullback ι).obj (L j)) hZ N hN (hNG ▸ hsupp)) G hG rfl hG0 i

end Assembly

end AlgebraicGeometry

end
