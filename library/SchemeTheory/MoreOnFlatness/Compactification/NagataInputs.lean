/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/NagataInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.RestrictIso
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure

/-!
# Admissible blowups and isomorphisms over an open

## Main results

* `AlgebraicGeometry.isProper_of_isAdmissibleBlowup`,
  `AlgebraicGeometry.isIso_morphismRestrict_of_isAdmissibleBlowup`: a `U`-admissible blowup is
  proper and an isomorphism over `U`.
* `AlgebraicGeometry.isOpenImmersion_lift_admissibleBlowup`: an open immersion to `X` with image in
  `U` lifts to open immersions to the `U`-admissible blowups of `X`.
* `AlgebraicGeometry.strictTransform_ideal_eq_ker`: the ideal of a strict transform is the kernel of
  the inclusion of the complement of the exceptional divisor.
* `DCAG.Compactification.exists_disjoint_isClosed_isConstructible_superset`: disjoint closed subsets
  of a quasi-compact and quasi-separated scheme lie in disjoint closed constructible subsets.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An admissible blowup is proper. -/
theorem isProper_of_isAdmissibleBlowup {X X' : Scheme.{u}} (U : X.Opens) (b : X' ⟶ X)
    (hb : DCAG.Blowup.IsAdmissibleBlowup U b) : IsProper b := by
  obtain ⟨I, hI, -, e, he⟩ := hb
  exact DCAG.Blowup.IsAdmissibleBlowup.isProper_of_fg e he
    ((finitePresentation_subschemeι_iff_isFiniteType I).mp hI)

/-- A `U`-admissible blowup is an isomorphism over `U`. -/
theorem isIso_morphismRestrict_of_isAdmissibleBlowup {X X' : Scheme.{u}} (U : X.Opens)
    (b : X' ⟶ X) (hb : DCAG.Blowup.IsAdmissibleBlowup U b) : IsIso (b ∣_ U) := by
  obtain ⟨I, -, hdisj, e, he⟩ := hb
  have h : IsIso (DCAG.Blowup.blowUpToBase I ∣_ U) :=
    DCAG.Blowup.isIso_blowUpToBase_restrict_of_subset_compl_support_reesData I U
      fun _ hz ↦ Set.disjoint_left.mp hdisj hz
  have h' : IsIso (e.hom ∣_ DCAG.Blowup.blowUpToBase I ⁻¹ᵁ U) := inferInstance
  rw [← he, morphismRestrict_comp]
  exact IsIso.comp_isIso' h' h

/-- If `b` is an isomorphism over the quasi-compact open `U`, then the inverse image of `U` is
quasi-compact. -/
theorem isCompact_preimage_of_isIso_morphismRestrict {X Y : Scheme.{u}} (b : X ⟶ Y)
    (U : Y.Opens) (hU : IsCompact (U : Set Y)) [IsIso (b ∣_ U)] :
    IsCompact ((b ⁻¹ᵁ U : X.Opens) : Set X) := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : CompactSpace (b ⁻¹ᵁ U).toScheme := (b ∣_ U).homeomorph.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- An open immersion `u : U ⟶ X` lifts to open immersions to the blowups of `X` that are admissible
for the image of `u`. -/
theorem isOpenImmersion_lift_admissibleBlowup {U X X' : Scheme.{u}} (u : U ⟶ X)
    [IsOpenImmersion u] (b : X' ⟶ X) (v : U ⟶ X')
    (hb : DCAG.Blowup.IsAdmissibleBlowup u.opensRange b) (hvb : v ≫ b = u) :
    IsOpenImmersion v := by
  have hrange : Set.range v.base ⊆ Set.range (b ⁻¹ᵁ u.opensRange).ι.base := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨v x, x, (congrArg (fun k : U ⟶ X ↦ k x) hvb).symm⟩, rfl⟩
  let l : U ⟶ (b ⁻¹ᵁ u.opensRange).toScheme := IsOpenImmersion.lift _ v hrange
  have hl : l ≫ (b ⁻¹ᵁ u.opensRange).ι = v := IsOpenImmersion.lift_fac _ _ _
  have := isIso_morphismRestrict_of_isAdmissibleBlowup u.opensRange b hb
  have h : IsOpenImmersion ((l ≫ (b ∣_ u.opensRange)) ≫ u.opensRange.ι) := by
    rwa [Category.assoc, morphismRestrict_ι, ← Category.assoc, hl, hvb]
  have := IsOpenImmersion.of_comp (l ≫ (b ∣_ u.opensRange)) u.opensRange.ι
  have := IsOpenImmersion.of_comp l (b ∣_ u.opensRange)
  rw [← hl]
  infer_instance

/-- The ideal of the functions supported on a closed set is the kernel of the inclusion of the
complement. -/
theorem supportedSectionsIdeal_eq_ker {X : Scheme.{u}} (Z : Set X) (hZ : IsClosed Z) :
    supportedSectionsIdeal Z =
      (Scheme.Opens.ι (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens)).ker := by
  refine le_antisymm ?_ ?_
  · rw [← Scheme.IdealSheafData.map_bot,
      Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
      ← restrict_isIso_iff_comap_bot]
    exact (isIso_restrict_iff_le_supportedSectionsIdeal Z hZ _).2 le_rfl
  · refine (isIso_restrict_iff_le_supportedSectionsIdeal Z hZ _).1 ?_
    rw [restrict_isIso_iff_comap_bot, ← le_bot_iff,
      ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]

/-- The ideal of the strict transform is the kernel of the inclusion of the complement of the
inverse image of the exceptional divisor. -/
theorem strictTransform_ideal_eq_ker {X S : Scheme.{u}} (f : X ⟶ S)
    (I : S.IdealSheafData) :
    DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I) =
      (Scheme.Opens.ι (⟨(DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I)
        (exceptionalIdeal I))ᶜ,
        ((exceptionalIdeal I).support.isClosed.preimage
          (pullback.snd f (blowUpToBase I)).continuous).isOpen_compl⟩ :
        (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens)).ker :=
  supportedSectionsIdeal_eq_ker _
    ((exceptionalIdeal I).support.isClosed.preimage
      (pullback.snd f (blowUpToBase I)).continuous)

end AlgebraicGeometry

namespace DCAG.Compactification

/-- In a prespectral space a compact subset of an open `O` lies in a quasi-compact open subset of
`O`. -/
theorem exists_isOpen_isCompact_between {Z : Type u} [TopologicalSpace Z] [PrespectralSpace Z]
    {A O : Set Z} (hAcompact : IsCompact A) (hOopen : IsOpen O) (hAO : A ⊆ O) :
    ∃ K : Set Z, IsOpen K ∧ IsCompact K ∧ A ⊆ K ∧ K ⊆ O := by
  choose B hB hAB hBO using fun a : A ↦
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (hAO a.2) hOopen
  obtain ⟨s, hs⟩ := hAcompact.elim_finite_subcover B (fun a ↦ (hB a).1)
    fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hAB _⟩
  exact ⟨⋃ a ∈ s, B a, isOpen_biUnion fun a _ ↦ (hB a).1,
    s.isCompact_biUnion fun a _ ↦ (hB a).2, hs, Set.iUnion₂_subset fun a _ ↦ hBO a⟩

/-- Disjoint closed subsets of a quasi-compact, quasi-separated and prespectral space lie in
disjoint closed constructible subsets. -/
theorem exists_disjoint_isClosed_isConstructible_superset {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [PrespectralSpace Z] [QuasiSeparatedSpace Z]
    (A B : Set Z) (hAclosed : IsClosed A) (hBclosed : IsClosed B) (hdisj : Disjoint A B) :
    ∃ A' B' : Set Z,
      A ⊆ A' ∧ B ⊆ B' ∧ IsClosed A' ∧ IsClosed B' ∧
        Topology.IsConstructible A' ∧ Topology.IsConstructible B' ∧ Disjoint A' B' := by
  have hBinAcomp : B ⊆ Aᶜ := fun x hxB hxA => Set.disjoint_left.mp hdisj hxA hxB
  obtain ⟨U, hUopen, hUcompact, hBU, hUB⟩ :=
    exists_isOpen_isCompact_between hBclosed.isCompact hAclosed.isOpen_compl hBinAcomp
  have hA'A : A ⊆ Uᶜ := fun x hx hxU => hUB hxU hx
  have hA'closed : IsClosed (Uᶜ : Set Z) := hUopen.isClosed_compl
  have hA'inBcomp : (Uᶜ : Set Z) ⊆ Bᶜ := fun _ hxA' hxB => hxA' (hBU hxB)
  obtain ⟨U', hU'open, hU'compact, hA'U', hU'Bcomp⟩ :=
    exists_isOpen_isCompact_between hA'closed.isCompact hBclosed.isOpen_compl hA'inBcomp
  exact ⟨Uᶜ, U'ᶜ, hA'A, fun x hxB hxU' => hU'Bcomp hxU' hxB, hA'closed,
    hU'open.isClosed_compl,
    (hUcompact.isConstructible hUopen).compl,
    (hU'compact.isConstructible hU'open).compl,
    Set.disjoint_left.mpr fun x hxA' hxB' => hxB' (hA'U' hxA')⟩

end DCAG.Compactification
