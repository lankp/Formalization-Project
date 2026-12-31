/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBirational/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeGenericPoints
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Preliminaries.Tags.StacksAttribute

/-!
# The spectra of the residue fields at the generic points

## Main results

* `AlgebraicGeometry.Scheme.isBirational_normalization`: the normalization of a reduced scheme is
  birational.
* `AlgebraicGeometry.Scheme.isIso_stalkMap_fromGenericPointResidueFields`: for `X` reduced, the
  morphism to `X` from the disjoint union of these spectra is an isomorphism on local rings.
* `AlgebraicGeometry.Scheme.genericPointResidueSpectrum_isReduced`: the disjoint union of the
  spectra of the residue fields at the generic points of a scheme `X` is reduced.
* `AlgebraicGeometry.Scheme.surjectiveOnStalks_fromGenericPointResidueFields`: its morphism to `X`
  is surjective on stalks.

## References

* [Stacks Project, Tag 035M](https://stacks.math.columbia.edu/tag/035M)
* [Stacks Project, Tag 0BXC](https://stacks.math.columbia.edu/tag/0BXC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The disjoint union of the spectra of the residue fields at the generic points is reduced. -/
instance genericPointResidueSpectrum_isReduced :
    IsReduced (genericPointResidueSpectrum X) := by
  unfold genericPointResidueSpectrum
  have : ∀ i, IsReduced ((sigmaOpenCover
      (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).X i) := fun η ↦
    inferInstanceAs (IsReduced (Spec (.of (X.residueField η.1))))
  exact IsReduced.of_openCover _
    (sigmaOpenCover (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))))

/-- The morphism to `X` from the disjoint union of the spectra of the residue fields at the generic
points is surjective on stalks. -/
instance surjectiveOnStalks_fromGenericPointResidueFields :
    SurjectiveOnStalks (fromGenericPointResidueFields X) := by
  unfold fromGenericPointResidueFields
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SurjectiveOnStalks)
    (sigmaOpenCover (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))))).mpr ?_
  change ∀ η : genericPoints X, SurjectiveOnStalks
    (Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η ≫
      Sigma.desc (fun η : genericPoints X ↦ X.fromSpecResidueField η.1))
  intro η
  rw [Sigma.ι_comp_desc]
  infer_instance

/-- A point of the summand indexed by a generic point `ζ` is sent to `ζ`. -/
private theorem fromGenericPointResidueFields_ι_apply (ζ : genericPoints X)
    (r : Spec (.of (X.residueField ζ.1))) :
    fromGenericPointResidueFields X
      (Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) ζ r) = ζ.1 := by
  change (Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) ζ ≫
    fromGenericPointResidueFields X) r = ζ.1
  rw [genericPointResidueSpectrum_ι_fromGenericPointResidueFields,
    X.fromSpecResidueField_apply]

/-- Every point of the coproduct of the generic-point residue spectra is sent to a generic point
of an irreducible component of `X`. -/
theorem mem_genericPoints_fromGenericPointResidueFields (s : genericPointResidueSpectrum X) :
    fromGenericPointResidueFields X s ∈ genericPoints X := by
  obtain ⟨⟨η, p⟩, rfl⟩ :=
    (sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).surjective s
  rw [sigmaMk_mk, fromGenericPointResidueFields_ι_apply]
  exact η.2

/-- The canonical morphism from the generic-point residue spectra is injective: each summand is
the spectrum of a field, hence a single point, and distinct summands are indexed by distinct
generic points of `X`. -/
theorem fromGenericPointResidueFields_injective :
    Function.Injective (fromGenericPointResidueFields X) := by
  intro s t hst
  obtain ⟨⟨η, p⟩, rfl⟩ :=
    (sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).surjective s
  obtain ⟨⟨ξ, q⟩, rfl⟩ :=
    (sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).surjective t
  simp only [sigmaMk_mk] at hst ⊢
  have hη : η = ξ := Subtype.ext
    (((fromGenericPointResidueFields_ι_apply X η p).symm.trans hst).trans
      (fromGenericPointResidueFields_ι_apply X ξ q))
  subst hη
  congr 1
  exact Subsingleton.elim _ _

/-- The image of the canonical morphism from the generic-point residue spectra is exactly the set
of generic points of the irreducible components of `X`. -/
theorem range_fromGenericPointResidueFields :
    Set.range (fromGenericPointResidueFields X) = genericPoints X := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨s, rfl⟩
    exact mem_genericPoints_fromGenericPointResidueFields X s
  · intro η hη
    refine ⟨sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))
      ⟨⟨η, hη⟩, (default : Spec (.of (X.residueField η)))⟩, ?_⟩
    rw [sigmaMk_mk]
    exact fromGenericPointResidueFields_ι_apply X ⟨η, hη⟩ _

variable [IsReduced X]

/-- For a reduced scheme the canonical morphism from the generic-point residue spectra is an
isomorphism on every stalk: it is surjective on stalks, and injective there because the stalk of
a reduced scheme at a generic point of an irreducible component is a field. -/
@[ega "IV 20.1.3.1" "partial"]
theorem isIso_stalkMap_fromGenericPointResidueFields (s : genericPointResidueSpectrum X) :
    IsIso ((fromGenericPointResidueFields X).stalkMap s) := by
  have hfield : IsField (X.presheaf.stalk (fromGenericPointResidueFields X s)) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _
      (mem_genericPoints_fromGenericPointResidueFields X s)
  let : Field (X.presheaf.stalk (fromGenericPointResidueFields X s)) := hfield.toField
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨RingHom.injective _, SurjectiveOnStalks.stalkMap_surjective _ s⟩

/-! ### Birationality of the normalization -/

omit [IsReduced X] in
/-- The normalization of `X` after the morphism to it from the spectra of the residue fields at the
generic points is the morphism from these spectra to `X`. -/
private theorem normalization_toNormalization_apply
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (s : genericPointResidueSpectrum X) :
    letI := quasiCompactFromGenericPointResidueFields X hX
    letI := quasiSeparatedFromGenericPointResidueFields X
    X.normalization hX ((fromGenericPointResidueFields X).toNormalization s) =
      fromGenericPointResidueFields X s := by
  let := quasiCompactFromGenericPointResidueFields X hX
  let := quasiSeparatedFromGenericPointResidueFields X
  let f := fromGenericPointResidueFields X
  change (f.toNormalization ≫ f.fromNormalization) s = f s
  rw [f.toNormalization_fromNormalization]

omit [IsReduced X] in
/-- Every generic point of a scheme is the image of a generic point of its
normalization. -/
private theorem exists_mem_genericPoints_normalization_eq
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    {η : X} (hη : η ∈ genericPoints X) :
    ∃ z ∈ genericPoints (X.normalizationScheme hX), X.normalization hX z = η := by
  let := quasiCompactFromGenericPointResidueFields X hX
  let := quasiSeparatedFromGenericPointResidueFields X
  let f := fromGenericPointResidueFields X
  obtain ⟨s, hs⟩ : η ∈ Set.range f := by rwa [range_fromGenericPointResidueFields]
  let Z : irreducibleComponents (X.normalizationScheme hX) :=
    ⟨irreducibleComponent (f.toNormalization s),
      irreducibleComponent_mem_irreducibleComponents _⟩
  let z : genericPoints (X.normalizationScheme hX) := genericPoints.ofComponent Z
  have hzZ : IsGenericPoint z.1 (Z : Set (X.normalizationScheme hX)) :=
    genericPoints.isGenericPoint_ofComponent Z
  have hspec : z.1 ⤳ f.toNormalization s := by
    rw [specializes_iff_mem_closure, hzZ]
    exact mem_irreducibleComponent
  have hηcl : η ∈ closure {X.normalization hX z.1} := by
    have h := (hspec.map (X.normalization hX).continuous).mem_closure
    rwa [normalization_toNormalization_apply X hX s, hs] at h
  have hsub : closure ({η} : Set X) ⊆ closure {X.normalization hX z.1} :=
    closure_minimal (Set.singleton_subset_iff.2 hηcl) isClosed_closure
  have hη' : closure ({η} : Set X) ∈ irreducibleComponents X := hη
  have heq : IsGenericPoint (X.normalization hX z.1) (closure ({η} : Set X)) :=
    (hη'.2 isIrreducible_singleton.closure hsub).antisymm hsub
  exact ⟨z.1, z.2, heq.eq isGenericPoint_closure⟩

private theorem isIso_stalkMap_normalization_toNormalization_aux {X : Scheme} [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    {s : genericPointResidueSpectrum X} [QuasiCompact X.fromGenericPointResidueFields]
    [QuasiSeparated X.fromGenericPointResidueFields] :
    let f := fromGenericPointResidueFields X
    Function.Injective (f.toNormalization.stalkMap s).hom →
    IsIso
      (Hom.stalkMap (X.normalization hX)
        ((Hom.toNormalization X.fromGenericPointResidueFields) s)) := by
  intro f htoInj
  have hcompIso : IsIso
      ((X.normalization hX).stalkMap (f.toNormalization s) ≫
        f.toNormalization.stalkMap s) := by
    rw [← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ f.toNormalization_fromNormalization s]
    have := isIso_stalkMap_fromGenericPointResidueFields X s
    exact IsIso.comp_isIso' (Iso.isIso_hom (X.presheaf.stalkCongr _)) inferInstance
  have hbij : Function.Bijective
      ((X.normalization hX).stalkMap (f.toNormalization s) ≫
        f.toNormalization.stalkMap s).hom :=
    ConcreteCategory.bijective_of_isIso _
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact fun a b hab ↦ hbij.1 (by
      simpa only [ConcreteCategory.comp_apply] using
        congrArg (f.toNormalization.stalkMap s).hom hab)
  · intro b
    obtain ⟨a, ha⟩ := hbij.2 ((f.toNormalization.stalkMap s).hom b)
    refine ⟨a, htoInj ?_⟩
    simpa only [ConcreteCategory.comp_apply] using ha

/-- The normalization of a reduced scheme induces isomorphisms on the stalks at the generic points
that come from the spectra of the residue fields. -/
private theorem isIso_stalkMap_normalization_toNormalization
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (s : genericPointResidueSpectrum X) :
    letI := quasiCompactFromGenericPointResidueFields X hX
    letI := quasiSeparatedFromGenericPointResidueFields X
    (fromGenericPointResidueFields X).toNormalization s ∈
        genericPoints (X.normalizationScheme hX) →
      IsIso ((X.normalization hX).stalkMap
        ((fromGenericPointResidueFields X).toNormalization s)) := by
  let := quasiCompactFromGenericPointResidueFields X hX
  let := quasiSeparatedFromGenericPointResidueFields X
  intro hz
  let f := fromGenericPointResidueFields X
  have : IsReduced (X.normalizationScheme hX) := by
    change IsReduced f.normalization
    infer_instance
  have hfield : IsField ((X.normalizationScheme hX).presheaf.stalk (f.toNormalization s)) :=
    isField_stalk_of_closure_mem_irreducibleComponents _ _ hz
  let : Field ((X.normalizationScheme hX).presheaf.stalk (f.toNormalization s)) :=
    hfield.toField
  have htoInj : Function.Injective (f.toNormalization.stalkMap s).hom :=
    RingHom.injective _
  exact isIso_stalkMap_normalization_toNormalization_aux hX htoInj

/-- **Stacks Project, Tag 0BXC.** The normalization morphism of a reduced scheme whose
quasi-compact opens have finitely many irreducible components is birational. -/
@[stacks 0BXC]
theorem isBirational_normalization
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsBirational (X.normalization hX) := by
  let := quasiCompactFromGenericPointResidueFields X hX
  let := quasiSeparatedFromGenericPointResidueFields X
  let f := fromGenericPointResidueFields X
  -- Every generic point of the normalization comes from the coproduct, by Tag 0AXP.
  have hlift : ∀ z : X.normalizationScheme hX, z ∈ genericPoints (X.normalizationScheme hX) →
      ∃ s : genericPointResidueSpectrum X, f.toNormalization s = z := by
    intro z hz
    obtain ⟨s, -, -, -, hs⟩ :=
      exists_genericPoint_irreducibleComponent_mapping_to f (x := z) (Z := closure {z}) hz rfl
    exact ⟨s, hs⟩
  have hfac := normalization_toNormalization_apply X hX
  refine isBirational_of_bijOn_of_isIso_stalkMap _ ⟨?_, ?_, ?_⟩ ?_
  · exact fun z hz ↦ normalization_mem_genericPoints X hX hz
  · intro z hz w hw hzw
    obtain ⟨s, hs⟩ := hlift z hz
    obtain ⟨t, ht⟩ := hlift w hw
    have : f s = f t := by rw [← hfac s, ← hfac t, hs, ht, hzw]
    rw [← hs, ← ht, fromGenericPointResidueFields_injective X this]
  · exact fun η hη ↦ exists_mem_genericPoints_normalization_eq X hX hη
  · intro z hz
    obtain ⟨s, rfl⟩ := hlift z hz
    exact isIso_stalkMap_normalization_toNormalization X hX s hz

end AlgebraicGeometry.Scheme
