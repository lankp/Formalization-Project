/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeJTwoLocal/JTwoTFAE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.List.TFAE
public import Preliminaries.MoreOnAlgebra.SingularLocus
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwo
public import SchemeTheory.Varieties.NormalizationQuotientDirectSum.RegularLocusOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The J-2 property is local

## Main results

* `AlgebraicGeometry.Scheme.isJ2_tfae`: a locally Noetherian scheme is J-2 if and only if the rings
  of all its affine opens are J-2, and if and only if it has an open covering by J-2 schemes.

## References

* [Stacks Project, Tag 07R4](https://stacks.math.columbia.edu/tag/07R4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The regular locus of `Spec R` is open if and only if `R` is J-1. -/
theorem isOpen_regularLocus_spec_iff (R : Type u) [CommRing R] :
    IsOpen (regularLocus (Spec (.of R))) ↔ _root_.IsJ1 R := by
  have h : regularLocus (Spec (.of R)) =
      {p : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
    ext p
    let : p.asIdeal.IsPrime := p.2
    change IsRegularLocalRing ((Spec (.of R)).presheaf.stalk p) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal)
    let e := (Spec.stalkIso (.of R) p).commRingCatIsoToRingEquiv
    exact ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩
  exact Iff.of_eq (congrArg IsOpen h)

/-- A locally Noetherian scheme locally of finite type over a J-2 scheme is J-2. -/
theorem isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (hX : IsJ2 X) (f : Y ⟶ X)
    [LocallyOfFiniteType f] : IsJ2 Y := by
  refine IsJ2.mk fun Z g hg ↦ ?_
  let : LocallyOfFiniteType g := hg
  let : LocallyOfFiniteType (g ≫ f) := locallyOfFiniteType_comp g f
  exact hX.isOpen_regularLocus (g ≫ f)

/-- If an affine open of a locally Noetherian scheme is a J-2 scheme, then its ring of functions is
J-2. -/
theorem isJ2_sectionRing_of_isJ2_affineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.affineOpens) (hU : IsJ2 U.1.toScheme) : _root_.IsJ2 Γ(X, U.1) := by
  intro A hA hAlg hFinite
  let : CommRing A := hA
  let : Algebra Γ(X, U.1) A := hAlg
  let : Algebra.FiniteType Γ(X, U.1) A := hFinite
  let φ : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (algebraMap Γ(X, U.1) A)
  have : LocallyOfFiniteType (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let g : Spec (.of A) ⟶ U.1.toScheme := Spec.map φ ≫ U.2.isoSpec.inv
  have : IsOpenImmersion U.2.isoSpec.inv := by infer_instance
  have : LocallyOfFiniteType U.2.isoSpec.inv := inferInstance
  have : LocallyOfFiniteType g := locallyOfFiniteType_comp _ _
  exact (isOpen_regularLocus_spec_iff A).mp (hU.isOpen_regularLocus g)

/-- The ring of functions of an affine open of a J-2 scheme is J-2. -/
theorem isJ2_sectionRing_of_isJ2 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : IsJ2 X) (U : X.affineOpens) : _root_.IsJ2 Γ(X, U.1) :=
  isJ2_sectionRing_of_isJ2_affineOpen U
    (isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian hX U.1.ι)

/-- If `X` has a covering by affine opens with J-2 rings, then the regular locus of every scheme
locally of finite type over `X` is open. -/
@[ega "IV 7.8.6" "more general"]
theorem isOpen_regularLocus_of_affineJ2_cover {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] {ι : Type u} (U : ι → X.affineOpens)
    (hU : (⨆ i, (U i).1) = ⊤) (hJ2 : ∀ i, _root_.IsJ2 Γ(X, (U i).1))
    (f : Y ⟶ X) [LocallyOfFiniteType f] : IsOpen (regularLocus Y) := by
  have hJ1 : ∀ (i : ι) (W : Y.affineOpens), W.1 ≤ f ⁻¹ᵁ (U i).1 → _root_.IsJ1 Γ(Y, W.1) := by
    intro i W e
    let : Algebra Γ(X, (U i).1) Γ(Y, W.1) := (f.appLE (U i).1 W.1 e).hom.toAlgebra
    let : Algebra.FiniteType Γ(X, (U i).1) Γ(Y, W.1) := f.finiteType_appLE (U i).2 W.2 e
    exact hJ2 i Γ(Y, W.1)
  have hmem : ∀ y : Y, ∃ W : Y.affineOpens, y ∈ W.1 ∧ _root_.IsJ1 Γ(Y, W.1) := by
    intro y
    obtain ⟨i, hi⟩ := (IsOpenCover.mk hU).exists_mem (f.base y)
    obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hyW, hWf⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hi (f ⁻¹ᵁ (U i).1).2
    exact ⟨⟨W, hW⟩, hyW, hJ1 i ⟨W, hW⟩ hWf⟩
  have hcover : regularLocus Y =
      ⋃ y : Y, regularLocus Y ∩ (((hmem y).choose.1 : Y.Opens) : Set Y) := by
    refine Set.eq_of_subset_of_subset (fun z hz ↦ ?_)
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
    exact Set.mem_iUnion.mpr ⟨z, hz, (hmem z).choose_spec.1⟩
  rw [hcover]
  exact isOpen_iUnion fun y ↦
    DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum.isOpen_regularLocus_inter_affineOpen
      Y (hmem y).choose (hmem y).choose_spec.2

/-- For a locally Noetherian scheme `X` the following are equivalent: `X` is J-2; `X` has a covering
by J-2 open subschemes; the rings of all affine opens are J-2; `X` has a covering by affine opens
with J-2 rings ([Stacks, Tag 07R4]). -/
@[stacks 07R4 "equivalent conditions"]
theorem isJ2_tfae (X : Scheme.{u}) [IsLocallyNoetherian X] :
    List.TFAE [
      IsJ2 X,
      ∃ (I : Type u) (U : I → X.Opens),
        (⨆ i, U i) = ⊤ ∧ ∀ i, IsJ2 (U i).toScheme,
      ∀ U : X.affineOpens, _root_.IsJ2 Γ(X, U.1),
      ∃ (I : Type u) (U : I → X.affineOpens),
        (⨆ i, (U i).1) = ⊤ ∧ ∀ i, _root_.IsJ2 Γ(X, (U i).1)] := by
  tfae_have 1 → 2 := fun hX ↦ ⟨PUnit.{u + 1}, fun _ ↦ ⊤, by simp,
    fun _ ↦ isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian hX (⊤ : X.Opens).ι⟩
  tfae_have 2 → 4 := by
    rintro ⟨I, U, hU, hJ⟩
    let J := Σ i : I, {V : X.affineOpens // V.1 ≤ U i}
    refine ⟨J, fun j ↦ j.2.1, ?_, ?_⟩
    · apply Opens.ext
      ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨i, hi⟩ := (IsOpenCover.mk hU).exists_mem x
      obtain ⟨_, ⟨W : X.Opens, hW, rfl⟩, hxW, hWU⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hi (U i).2
      exact ⟨⟨i, ⟨⟨W, hW⟩, hWU⟩⟩, hxW⟩
    · intro j
      exact isJ2_sectionRing_of_isJ2_affineOpen j.2.1
        (isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian (hJ j.1) (X.homOfLE j.2.2))
  tfae_have 4 → 1 := by
    rintro ⟨I, U, hU, hJ⟩
    refine IsJ2.mk fun Y f hf ↦ ?_
    let : LocallyOfFiniteType f := hf
    exact isOpen_regularLocus_of_affineJ2_cover U hU hJ f
  tfae_have 1 → 3 := fun hX U ↦ isJ2_sectionRing_of_isJ2 hX U
  tfae_have 3 → 4 := fun h ↦ ⟨X.affineOpens, id, iSup_affineOpens_eq_top X, h⟩
  tfae_finish

end AlgebraicGeometry.Scheme
