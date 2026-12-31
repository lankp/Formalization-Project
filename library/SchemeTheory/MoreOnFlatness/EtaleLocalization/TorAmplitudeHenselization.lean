/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/TorAmplitudeHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.FlatHenselization
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# Tor amplitude over a henselization

Let $R$ be a local ring, let $R^h$ be its henselization and let $R^{sh}$ be its henselization with
respect to an extension of the residue field. A complex of $R^{sh}$-modules has tor amplitude in
$[a, b]$ over $R$ if and only if it has tor amplitude in $[a, b]$ over $R^h$ and if and only if it
has tor amplitude in $[a, b]$ over $R^{sh}$.

## Main results

* `torAmplitude_tfae_henselization`

## References

* [Stacks Project, Tag 0DK0](https://stacks.math.columbia.edu/tag/0DK0)
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u uh ush v w x z m n

attribute [local instance] HasDerivedCategory.standard

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomologicalComplex DCAG.TorAmplitude CochainComplex

/-- Tor amplitude is invariant under quasi-isomorphisms. -/
private lemma torAmplitude_iff_of_quasiIso {R : Type u} [CommRing R]
    {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (f : P ⟶ Q) [QuasiIso f] (a b : ℤ) :
    FaithfullyFlat.HasTorAmplitude P a b ↔ FaithfullyFlat.HasTorAmplitude Q a b := by
  have he (M : ModuleCat.{u} R) (i : ℤ) :
      IsZero (FaithfullyFlat.derivedTensorHomology P M i) ↔
        IsZero (FaithfullyFlat.derivedTensorHomology Q M i) := by
    have hproj : ∀ n : ℤ, Projective ((FaithfullyFlat.projResComplex M).X n) := by
      intro n
      change Projective (((ProjectiveResolution.of M).complex.extend
        ComplexShape.embeddingDownNat).X n)
      infer_instance
    have hLE : (FaithfullyFlat.projResComplex M).IsStrictlyLE 0 := by
      change CochainComplex.IsStrictlyLE
        ((ProjectiveResolution.of M).complex.extend ComplexShape.embeddingDownNat) 0
      infer_instance
    have := quasiIso_tensorRight_map
      (kFlat_of_isStrictlyLE_projective (FaithfullyFlat.projResComplex M) 0 hproj) f
    exact (asIso (homologyMap ((tensorRight (FaithfullyFlat.projResComplex M)).map f) i)).isZero_iff
  exact ⟨fun h M i hi => (he M i).mp (h M i hi),
    fun h M i hi => (he M i).mpr (h M i hi)⟩

/-- For a complex of flat modules bounded above, tor amplitude in `[a, b]` is the vanishing of the
cohomology of the termwise tensor products outside `[a, b]`. -/
private lemma torAmplitude_iff_termwise {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hflat : ∀ i, Module.Flat R (P.X i)) (a : ℤ) :
    FaithfullyFlat.HasTorAmplitude P a b ↔ Termwise.HasTorAmplitudeIn P a b := by
  have := hflat
  have hbound : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i) :=
    ⟨b, (CochainComplex.isStrictlyLE_iff P b).mp inferInstance⟩
  exact (hasTorAmplitude_iff_hasTorAmplitude0DJF (canonicalTensorComparison R)
    (canonicalTensorIsLeftDerived R) P (CochainComplex.KFlat.kFlat_of_flat P b)
    hbound hflat a b).symm.trans
      (hasTorAmplitude_iff_termwise_of_flat (canonicalTensorComparison R)
        (canonicalTensorIsLeftDerived R) P hbound hflat a b)

/-- The cohomology of a complex with tor amplitude in `[a, b]` vanishes outside `[a, b]`. -/
private lemma torAmplitude_isZero_homology {R : Type u} [CommRing R]
    {P : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (h : FaithfullyFlat.HasTorAmplitude P a b) (i : ℤ) (hi : i < a ∨ b < i) :
    IsZero (P.homology i) :=
  (derivedTensorHomologyUnitIso R P i).isZero_iff.mp (h (ModuleCat.of R R) i hi)

/-- A complex of flat modules in degrees `≤ b` has tor amplitude in `[a, b]` if and only if its
cohomology vanishes below `a` and its opcycles in degree `a` are flat. -/
private lemma torAmplitude_iff_isGE_flat_opcycles {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [P.IsStrictlyLE b]
    (hflat : ∀ i, Module.Flat R (P.X i)) :
    FaithfullyFlat.HasTorAmplitude P a b ↔ P.IsGE a ∧ Module.Flat R (P.opcycles a) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [CochainComplex.isGE_iff]
      intro i hi
      rw [exactAt_iff_isZero_homology]
      exact torAmplitude_isZero_homology h i (Or.inl hi)
    · have := Termwise.cokernel_flat_of_termwise_torAmplitude P a b hflat
        ((torAmplitude_iff_termwise P b hflat a).mp h)
      let e : P.opcycles a ≅ (cokernel (P.d (a - 1) a) : ModuleCat.{u} R) :=
        IsColimit.coconePointUniqueUpToIso (P.opcyclesIsCokernel (a - 1) a (by simp))
          (colimit.isColimit _)
      exact Module.Flat.of_linearEquiv e.toLinearEquiv
  · rintro ⟨hGE, hop⟩
    have : (P.truncGE a).IsStrictlyLE b := truncGE_isStrictlyLE P a b inferInstance
    apply (torAmplitude_iff_of_quasiIso (P.πTruncGE a) a b).mpr
    apply (torAmplitude_iff_termwise (P.truncGE a) b (flat_truncGE P a) a).mpr
    intro M i hi
    have hz : IsZero ((P.truncGE a).X i) := by
      rcases hi with hi | hi
      · exact CochainComplex.isZero_of_isStrictlyGE _ a i hi
      · exact CochainComplex.isZero_of_isStrictlyLE _ b i hi
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ ((tensorRight M).map_isZero hz)

/-- Restriction of scalars preserves and reflects the vanishing of cohomology. -/
private lemma isZero_homology_restrictScalars_iff {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : CochainComplex (ModuleCat.{u} B) ℤ) (i : ℤ) :
    IsZero (((CochainComplex.restrictScalars f).obj P).homology i) ↔
      IsZero (P.homology i) :=
  ((P.sc i).mapHomologyIso (ModuleCat.restrictScalars f)).isZero_iff.trans
    (FaithfullyFlat.isZero_restrictScalars_iff f (P.homology i))

/-- Restriction of scalars preserves and reflects the vanishing of cohomology below `a`. -/
private lemma isGE_restrictScalars_iff {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : CochainComplex (ModuleCat.{u} B) ℤ) (a : ℤ) :
    ((CochainComplex.restrictScalars f).obj P).IsGE a ↔ P.IsGE a := by
  simp only [CochainComplex.isGE_iff, exactAt_iff_isZero_homology,
    isZero_homology_restrictScalars_iff]

/-- Restriction of scalars preserves and reflects the vanishing of cohomology above `b`. -/
private lemma isLE_restrictScalars_iff {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : CochainComplex (ModuleCat.{u} B) ℤ) (b : ℤ) :
    ((CochainComplex.restrictScalars f).obj P).IsLE b ↔ P.IsLE b := by
  simp only [CochainComplex.isLE_iff, exactAt_iff_isZero_homology,
    isZero_homology_restrictScalars_iff]

/-- The cohomology of a complex with tor amplitude in `[a, b]` vanishes above `b`. -/
private lemma torAmplitude_isLE {R : Type u} [CommRing R]
    {P : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (h : FaithfullyFlat.HasTorAmplitude P a b) : P.IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  exact torAmplitude_isZero_homology h i (Or.inr hi)

/-- A complex with cohomology in degrees `≤ b` is quasi-isomorphic to a complex of flat modules in
degrees `≤ b`. -/
private lemma exists_flat_isStrictlyLE_quasiIso {R : Type u} [CommRing R] [Small.{m} R]
    (P : CochainComplex (ModuleCat.{m} R) ℤ) (b : ℤ) [P.IsLE b] :
    ∃ (E : CochainComplex (ModuleCat.{m} R) ℤ) (g : E ⟶ P),
      QuasiIso g ∧ E.IsStrictlyLE b ∧ ∀ i, Module.Flat R (E.X i) := by
  obtain ⟨PR, -⟩ := CochainComplex.exists_projectiveResolutionLE_epi b (P.truncLE b) inferInstance
  have : QuasiIso PR.α := PR.quasiIso
  exact ⟨PR.complex, PR.α ≫ P.ιTruncLE b, inferInstance, PR.boundedAbove,
    fun i => by have := PR.projective i; infer_instance⟩

/-- Flatness is invariant under isomorphisms. -/
private lemma flat_iff_of_iso {R : Type u} [CommRing R] {M N : ModuleCat.{v} R} (e : M ≅ N) :
    Module.Flat R M ↔ Module.Flat R N :=
  ⟨fun h => h.of_linearEquiv e.symm.toLinearEquiv, fun h => h.of_linearEquiv e.toLinearEquiv⟩

/-- Let `f : A →+* B` be such that a `B`-module is flat if and only if it is flat over `A`. A
complex of `B`-modules with cohomology in degrees `≤ b` has tor amplitude in `[a, b]` over `B` if
and only if it has it over `A`. -/
private lemma torAmplitude_restrictScalars_iff_of_isLE {A B : Type u}
    [CommRing A] [CommRing B] (f : A →+* B)
    (hflat : ∀ N : ModuleCat.{u} B,
      Module.Flat A ((ModuleCat.restrictScalars f).obj N) ↔ Module.Flat B N)
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ) [P.IsLE b] :
    FaithfullyFlat.HasTorAmplitude ((CochainComplex.restrictScalars f).obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  obtain ⟨E, g, hg, hE, hEflat⟩ := exists_flat_isStrictlyLE_quasiIso P b
  have : QuasiIso ((CochainComplex.restrictScalars f).map g) := by
    change QuasiIso (((ModuleCat.restrictScalars f).mapHomologicalComplex _).map _)
    infer_instance
  rw [← torAmplitude_iff_of_quasiIso g a b,
    ← torAmplitude_iff_of_quasiIso ((CochainComplex.restrictScalars f).map g) a b]
  have hERflat : ∀ i, Module.Flat A (((CochainComplex.restrictScalars f).obj E).X i) :=
    fun i => (hflat (E.X i)).mpr (hEflat i)
  have : ((CochainComplex.restrictScalars f).obj E).IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff
      (K := E) (ModuleCat.restrictScalars f) b).mpr inferInstance
  rw [torAmplitude_iff_isGE_flat_opcycles _ a b hEflat,
    torAmplitude_iff_isGE_flat_opcycles _ a b hERflat, isGE_restrictScalars_iff]
  exact and_congr_right fun _ => (flat_iff_of_iso
    ((E.sc a).mapOpcyclesIso (ModuleCat.restrictScalars f))).trans (hflat (E.opcycles a))

/-- Let `f : A →+* B` be such that a `B`-module is flat if and only if it is flat over `A`. A
complex of `B`-modules has tor amplitude in `[a, b]` over `B` if and only if it has it over `A`. -/
private lemma torAmplitude_restrictScalars_iff {A B : Type u}
    [CommRing A] [CommRing B] (f : A →+* B)
    (hflat : ∀ N : ModuleCat.{u} B,
      Module.Flat A ((ModuleCat.restrictScalars f).obj N) ↔ Module.Flat B N)
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ) :
    FaithfullyFlat.HasTorAmplitude ((CochainComplex.restrictScalars f).obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  constructor
  · intro h
    have : P.IsLE b := (isLE_restrictScalars_iff f P b).mp (torAmplitude_isLE h)
    exact (torAmplitude_restrictScalars_iff_of_isLE f hflat P a b).mp h
  · intro h
    have := torAmplitude_isLE h
    exact (torAmplitude_restrictScalars_iff_of_isLE f hflat P a b).mpr h

/-- Tor amplitude of an object of the derived category is invariant under isomorphisms. -/
private lemma hasTorAmplitudeCanonical_iff_of_iso {R : Type u} [CommRing R]
    {K L : DerivedCategory (ModuleCat.{u} R)} (e : K ≅ L) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R K a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical R L a b :=
  ⟨AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

/-- Tor amplitude in the derived category is invariant under quasi-isomorphisms of complexes. -/
private lemma hasTorAmplitudeCanonical_iff_of_quasiIso {R : Type u} [CommRing R]
    {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (f : P ⟶ Q) [QuasiIso f] (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj Q) a b :=
  hasTorAmplitudeCanonical_iff_of_iso (asIso (DerivedCategory.Q.map f)) a b

/-- For a complex of flat modules in degrees `≤ b`, tor amplitude in the derived category is tor
amplitude of the complex. -/
private lemma hasTorAmplitudeCanonical_iff_hasTorAmplitude_of_boundedProjective
    {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyLE b] (hflat : ∀ i, Module.Flat R (P.X i)) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  have hbound : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i) :=
    ⟨b, (CochainComplex.isStrictlyLE_iff P b).mp inferInstance⟩
  exact (hasTorAmplitudeIn_canonical_iff R (DerivedCategory.Q.obj P) a b).symm.trans
    ((hasTorAmplitudeIn_iff_hasTorAmplitude
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R)
      (canonicalTensorComparison R) (canonicalTensorIsLeftDerived R)
      (DerivedCategory.Q.obj P) a b).trans
      (hasTorAmplitude_iff_hasTorAmplitude0DJF (canonicalTensorComparison R)
        (canonicalTensorIsLeftDerived R) P (CochainComplex.KFlat.kFlat_of_flat P b)
        hbound hflat a b))

/-- The cohomology of a complex with tor amplitude in `[a, b]` in the derived category vanishes
above `b`. -/
private lemma hasTorAmplitudeCanonical_isLE {R : Type u} [CommRing R]
    {P : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (h : DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj P) a b) :
    P.IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  have h' := (DCAG.TorAmplitude.hasTorAmplitudeIn_iff_hasTorAmplitude
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R)
    (DCAG.TorAmplitude.canonicalTensorComparison R)
    (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R)
    (DerivedCategory.Q.obj P) a b).mp
      ((DCAG.TorAmplitude.hasTorAmplitudeIn_canonical_iff R
        (DerivedCategory.Q.obj P) a b).mpr h)
  exact DCAG.TorAmplitude.isZero_homology_of_hasTorAmplitude
    (DCAG.TorAmplitude.canonicalTensorComparison R)
    (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R) P a b h' i (Or.inr hi)

/-- For a complex with cohomology in degrees `≤ b`, tor amplitude in the derived category is tor
amplitude of the complex. -/
private lemma hasTorAmplitudeCanonical_iff_hasTorAmplitude_of_isLE {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [P.IsLE b] :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  obtain ⟨E, g, hg, hE, hEflat⟩ := exists_flat_isStrictlyLE_quasiIso P b
  rw [← hasTorAmplitudeCanonical_iff_of_quasiIso g a b, ← torAmplitude_iff_of_quasiIso g a b]
  exact hasTorAmplitudeCanonical_iff_hasTorAmplitude_of_boundedProjective E a b hEflat

/-- Tor amplitude in the derived category is tor amplitude of the complex. -/
private lemma hasTorAmplitudeCanonical_iff_hasTorAmplitude {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R (DerivedCategory.Q.obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  constructor
  · intro h
    have := hasTorAmplitudeCanonical_isLE h
    exact (hasTorAmplitudeCanonical_iff_hasTorAmplitude_of_isLE P a b).mp h
  · intro h
    have := torAmplitude_isLE h
    exact (hasTorAmplitudeCanonical_iff_hasTorAmplitude_of_isLE P a b).mpr h

/-- Tor amplitude after lifting the universe is the existence of a flat representative of the lifted
object. -/
private lemma canonicalLift_iff_hasFlatRepresentative
    {R : Type u} [CommRing R] {K : DerivedCategory (ModuleCat.{v} R)}
    (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, v, w} K a b ↔
      DCAG.TorAmplitude.HasFlatRepresentative
        ((DCAG.TorAmplitude.moduleLift.{u, v, w} R).mapDerivedCategory.obj K) a b := by
  unfold DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift
  exact DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
    (ULift.{max v w} R) _ a b

/-- Let `f : A →+* B` be such that a `B`-module is flat if and only if it is flat over `A`. A
complex of `B`-modules has tor amplitude in `[a, b]` in the derived category of `B` if and only if
it has it in that of `A`. -/
private lemma canonical_restrictScalars_iff {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B)
    (hflat : ∀ N : ModuleCat.{u} B,
      Module.Flat A ((ModuleCat.restrictScalars f).obj N) ↔ Module.Flat B N)
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical A
        (DerivedCategory.Q.obj ((CochainComplex.restrictScalars f).obj P)) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical B (DerivedCategory.Q.obj P) a b :=
  (hasTorAmplitudeCanonical_iff_hasTorAmplitude _ a b).trans
    ((torAmplitude_restrictScalars_iff f hflat P a b).trans
      (hasTorAmplitudeCanonical_iff_hasTorAmplitude _ a b).symm)

/-- Lifting the universe of modules commutes with restriction of scalars. -/
private noncomputable def moduleLiftRestrictScalarsIso
    {A : Type u} {B : Type uh} [CommRing A] [CommRing B]
    (f : A →+* B)
    (P : CochainComplex (ModuleCat.{max u (max uh x)} B) ℤ) :
    (((DCAG.TorAmplitude.moduleLift.{u, max u (max uh x),
      max u (max uh x)} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≅
    (((ModuleCat.restrictScalars
      f.ulift.{max u (max uh x), max u (max uh x)}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((DCAG.TorAmplitude.moduleLift.{uh, max u (max uh x),
        max u (max uh x)} B).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ => rfl

/-- Tor amplitude after lifting the universe is tor amplitude of the lifted complex. -/
private lemma canonicalLift_iff_canonical_moduleLift
    {A : Type u} [CommRing A]
    (P : CochainComplex (ModuleCat.{m} A) ℤ) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n}
        (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical (ULift.{max m n} A)
        (DerivedCategory.Q.obj
          (((DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) a b := by
  rw [canonicalLift_iff_hasFlatRepresentative.{u, m, n}]
  let L := (((DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P)
  let e := (DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapDerivedCategoryFactors.app P
  have he : DCAG.TorAmplitude.HasFlatRepresentative.{max u (max m n), 0}
      ((DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapDerivedCategory.obj
        (DerivedCategory.Q.obj P)) a b ↔
      DCAG.TorAmplitude.HasFlatRepresentative (DerivedCategory.Q.obj L) a b :=
    ⟨hasFlatRepresentative_of_iso e, hasFlatRepresentative_of_iso e.symm⟩
  exact he.trans
    (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
      (ULift.{max m n} A) (DerivedCategory.Q.obj L) a b).symm

/-- Lifting the universe preserves and reflects the vanishing of cohomology. -/
private lemma moduleLift_isZero_homology_iff
    {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{m} A) ℤ) (i : ℤ) :
    IsZero ((((DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i) ↔ IsZero (P.homology i) := by
  let F := DCAG.TorAmplitude.moduleLift.{u, m, n} A
  exact ((P.sc i).mapHomologyIso F).isZero_iff.trans
    ⟨IsZero.of_full_of_faithful_of_isZero F _, F.map_isZero⟩

/-- A module is flat if and only if its lift is flat over the lifted ring. -/
private lemma moduleLift_flat_iff
    {A : Type u} [CommRing A] (N : ModuleCat.{m} A) :
    Module.Flat (ULift.{max m n} A)
        ((DCAG.TorAmplitude.moduleLift.{u, m, n} A).obj N) ↔
      Module.Flat A N := by
  change Module.Flat (ULift.{max m n} A) (ULift.{max u n} N) ↔ Module.Flat A N
  rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]

/-- Lifting the universe preserves and reflects the vanishing of cohomology below `a`. -/
private lemma moduleLift_isGE_iff
    {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{m} A) ℤ) (a : ℤ) :
    CochainComplex.IsGE (((DCAG.TorAmplitude.moduleLift.{u, m, n} A).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) a ↔ P.IsGE a := by
  simp only [CochainComplex.isGE_iff, exactAt_iff_isZero_homology,
    moduleLift_isZero_homology_iff]

/-- Let `P` be isomorphic in the derived category to a complex `E` of flat modules in degrees `≤ b`.
Then `P` has tor amplitude in `[a, b]` if and only if the cohomology of `E` vanishes below `a` and
its opcycles in degree `a` are flat. -/
private lemma moduleLift_iff_flatResolutionCriterion
    {A : Type u} [CommRing A]
    (P E : CochainComplex (ModuleCat.{m} A) ℤ) (a b : ℤ)
    (hEstrict : E.IsStrictlyLE b)
    (hEflat : ∀ i, Module.Flat A (E.X i))
    (hiso : Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj E)) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n}
        (DerivedCategory.Q.obj P) a b ↔
      E.IsGE a ∧ Module.Flat A (E.opcycles a) := by
  let F := DCAG.TorAmplitude.moduleLift.{u, m, n} A
  let LE := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  have : CochainComplex.IsStrictlyLE LE b :=
    (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff (K := E) F b).mpr hEstrict
  obtain ⟨e⟩ := hiso
  let e' := (F.mapDerivedCategoryFactors.app P).symm ≪≫ F.mapDerivedCategory.mapIso e ≪≫
    F.mapDerivedCategoryFactors.app E
  exact (canonicalLift_iff_canonical_moduleLift.{u, m, n} P a b).trans <|
    (hasTorAmplitudeCanonical_iff_of_iso e' a b).trans <|
    (hasTorAmplitudeCanonical_iff_hasTorAmplitude LE a b).trans <|
    (torAmplitude_iff_isGE_flat_opcycles LE a b fun i ↦
      (moduleLift_flat_iff.{u, m, n} (E.X i)).mpr (hEflat i)).trans <|
    and_congr (moduleLift_isGE_iff.{u, m, n} E a) <|
      (flat_iff_of_iso ((E.sc a).mapOpcyclesIso F)).trans
      (moduleLift_flat_iff.{u, m, n} (E.opcycles a))

/-- For a complex isomorphic in the derived category to a complex of flat modules in degrees `≤ b`,
tor amplitude in `[a, b]` does not depend on the lifting universe. -/
private lemma canonicalLift_ambient_independent
    {A : Type u} [CommRing A]
    (P E : CochainComplex (ModuleCat.{m} A) ℤ) (a b : ℤ)
    (hEstrict : E.IsStrictlyLE b)
    (hEflat : ∀ i, Module.Flat A (E.X i))
    (hiso : Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj E)) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n}
        (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, x}
        (DerivedCategory.Q.obj P) a b :=
  (moduleLift_iff_flatResolutionCriterion.{u, m, n} P E a b hEstrict hEflat hiso).trans
    (moduleLift_iff_flatResolutionCriterion.{u, m, x} P E a b hEstrict hEflat hiso).symm

/-- The cohomology of a complex with tor amplitude in `[a, b]` after lifting the universe vanishes
above `b`. -/
private lemma canonicalLift_isLE
    {A : Type u} [CommRing A]
    (P : CochainComplex (ModuleCat.{m} A) ℤ) (a b : ℤ)
    (h : DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n}
      (DerivedCategory.Q.obj P) a b) : P.IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  obtain ⟨E, -, -, hLE, ⟨e⟩⟩ := (canonicalLift_iff_hasFlatRepresentative.{u, m, n} a b).mp h
  have hzeroE : IsZero (E.homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (CochainComplex.isZero_of_isStrictlyLE E b i hi)
  let F := DCAG.TorAmplitude.moduleLift.{u, m, n} A
  let LP : CochainComplex (ModuleCat.{max u m n} (ULift.{max m n} A)) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hqiso : DerivedCategory.Q.obj LP ≅ DerivedCategory.Q.obj E :=
    (F.mapDerivedCategoryFactors.app P).symm ≪≫ e
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{max u m n} (ULift.{max m n} A)) i
  let fac := DerivedCategory.homologyFunctorFactors
    (ModuleCat.{max u m n} (ULift.{max m n} A)) i
  have hiso : LP.homology i ≅ E.homology i :=
    (fac.app LP).symm ≪≫ H.mapIso hqiso ≪≫ fac.app E
  exact (moduleLift_isZero_homology_iff.{u, m, n} P i).mp (hzeroE.of_iso hiso)

/-- Tor amplitude does not depend on the lifting universe. -/
private lemma canonicalLift_ambient_independent_any
    {A : Type u} [CommRing A] [Small.{m} A]
    (P : CochainComplex (ModuleCat.{m} A) ℤ) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n}
        (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, x}
        (DerivedCategory.Q.obj P) a b := by
  constructor
  · intro h
    have := canonicalLift_isLE.{u, m, n} P a b h
    obtain ⟨E, g, hg, hE, hEflat⟩ := exists_flat_isStrictlyLE_quasiIso P b
    exact (canonicalLift_ambient_independent.{u, x, m, n} P E a b hE hEflat
      ⟨(asIso (DerivedCategory.Q.map g)).symm⟩).mp h
  · intro h
    have := canonicalLift_isLE.{u, m, x} P a b h
    obtain ⟨E, g, hg, hE, hEflat⟩ := exists_flat_isStrictlyLE_quasiIso P b
    exact (canonicalLift_ambient_independent.{u, x, m, n} P E a b hE hEflat
      ⟨(asIso (DerivedCategory.Q.map g)).symm⟩).mpr h

/-- An equivalence of tor amplitudes for one lifting universe gives the equivalence for all lifting
universes. -/
private lemma canonicalLift_iff_of_ambient
    {A : Type u} {B : Type uh} [CommRing A] [CommRing B] [Small.{m} A] [Small.{m} B]
    {P : CochainComplex (ModuleCat.{m} A) ℤ} {Q : CochainComplex (ModuleCat.{m} B) ℤ} {a b : ℤ}
    (h : DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, m}
        (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{uh, m, m}
        (DerivedCategory.Q.obj Q) a b) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u, m, n} (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{uh, m, x}
        (DerivedCategory.Q.obj Q) a b :=
  (canonicalLift_ambient_independent_any P a b).trans
    (h.trans (canonicalLift_ambient_independent_any Q a b).symm)

/-- Let `f : A →+* B` be such that a `B`-module is flat if and only if it is flat over `A`. Then the
same holds for modules over the lift of `B` to a larger universe and the lift of `A`. -/
private lemma flat_ulift_restrictScalars_iff
    {A : Type u} {B : Type uh} [CommRing A] [CommRing B] (f : A →+* B)
    (hflat : ∀ (N : Type max u uh z) [AddCommGroup N] [Module B N],
      letI : Module A N := Module.compHom N f
      Module.Flat A N ↔ Module.Flat B N)
    (N : ModuleCat.{max u uh z} (ULift.{max u uh z, uh} B)) :
    Module.Flat (ULift.{max u uh z, u} A)
      ((ModuleCat.restrictScalars f.ulift.{max u uh z, max u uh z}).obj N) ↔
      Module.Flat (ULift.{max u uh z, uh} B) N := by
  let : Module B N := Module.compHom N
    (ULift.ringEquiv.{uh, max u uh z} (R := B)).symm.toRingHom
  let : Module A N := Module.compHom N f
  have hA : Module.Flat (ULift.{max u uh z, u} A)
      ((ModuleCat.restrictScalars f.ulift.{max u uh z, max u uh z}).obj N) ↔ Module.Flat A N := by
    let : Module (ULift.{max u uh z, u} A) N := Module.compHom N f.ulift.{max u uh z, max u uh z}
    change Module.Flat (ULift.{max u uh z, u} A) N ↔ Module.Flat A N
    exact Module.Flat.ulift_left_iff
  have hB : Module.Flat (ULift.{max u uh z, uh} B) N ↔ Module.Flat B N := by
    let : Module (ULift.{max u uh z, uh} B) N := Module.compHom N (RingHom.id _)
    change Module.Flat (ULift.{max u uh z, uh} B) N ↔ Module.Flat B N
    exact Module.Flat.ulift_left_iff
  exact hA.trans ((hflat N).trans hB.symm)

/-- Let `f : A →+* B` be such that a `B`-module is flat if and only if it is flat over `A`. A
complex of `B`-modules has tor amplitude in `[a, b]` over `B` if and only if it has it over `A`. -/
private lemma canonicalLift_restrictScalars_iff
    {A : Type u} {B : Type uh} [CommRing A] [CommRing B]
    (f : A →+* B)
    (hflat : ∀ (N : Type max u uh z) [AddCommGroup N] [Module B N],
      letI : Module A N := Module.compHom N f
      Module.Flat A N ↔ Module.Flat B N)
    (P : CochainComplex (ModuleCat.{max u uh z} B) ℤ) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{u,
        max u uh z, max u uh z}
        (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))
        a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift.{uh,
        max u uh z, max u uh z} (DerivedCategory.Q.obj P) a b := by
  have hleft := canonicalLift_iff_canonical_moduleLift.{u, max u uh z}
    (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) a b
  have hright := canonicalLift_iff_canonical_moduleLift.{uh, max u uh z} P a b
  let LP := (((DCAG.TorAmplitude.moduleLift.{uh, max u uh z,
    max u uh z} B).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  let e := moduleLiftRestrictScalarsIso.{u, uh, z} f P
  have he : DCAG.TorAmplitude.HasTorAmplitudeCanonical (ULift.{max u uh z} A)
      (DerivedCategory.Q.obj
        (((DCAG.TorAmplitude.moduleLift.{u, max u uh z,
          max u uh z} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)))
        a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical (ULift.{max u uh z} A)
        (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars
            f.ulift.{max u uh z, max u uh z}).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj LP)) a b :=
    hasTorAmplitudeCanonical_iff_of_iso (DerivedCategory.Q.mapIso e) a b
  exact hleft.trans (he.trans
    ((canonical_restrictScalars_iff f.ulift (flat_ulift_restrictScalars_iff f hflat) LP a b).trans
      hright.symm))

variable {R : Type u} {Rh : Type uh} {Rsh : Type ush} [CommRing R] [IsLocalRing R]
  [CommRing Rh] [IsLocalRing Rh] [CommRing Rsh] [IsLocalRing Rsh]
  [Algebra R Rh] [Algebra Rh Rsh] [Algebra R Rsh] [IsScalarTower R Rh Rsh]
  [IsHenselization R (ResidueField R) Rh]
  {K : Type v} [Field K] [Algebra (ResidueField R) K]
  [IsHenselization R K Rsh]

include K

/-- Let `Rh` be the henselization of a local ring `R` and let `Rsh` be a henselization with respect
to an extension `K` of the residue field. For a complex of `Rsh`-modules, tor amplitude in `[a, b]`
over `R`, over `Rh` and over `Rsh` are equivalent. -/
@[stacks 0DK0 "conditions (1)--(3)"]
theorem torAmplitude_tfae_henselization
    (Msh : CochainComplex (ModuleCat.{max u uh ush w} Rsh) ℤ) (a b : ℤ) :
    List.TFAE
      [DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift
        (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars (algebraMap R Rsh)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Msh)) a b,
       DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift
        (DerivedCategory.Q.obj
          (((ModuleCat.restrictScalars (algebraMap Rh Rsh)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Msh)) a b,
       DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift
         (DerivedCategory.Q.obj Msh) a b] := by
  have hR := canonicalLift_iff_of_ambient
    (canonicalLift_restrictScalars_iff.{u, ush, max uh w} (algebraMap R Rsh)
      (fun N _ _ ↦ (flat_tfae_henselization (R := R) (Rh := Rh) (K := K) (Msh := N)).out 1 3) Msh a
        b)
  have hRh := canonicalLift_iff_of_ambient
    (canonicalLift_restrictScalars_iff.{uh, ush, max u w} (algebraMap Rh Rsh)
      (fun N _ _ ↦ (flat_tfae_henselization (R := R) (Rh := Rh) (K := K) (Msh := N)).out 2 3) Msh a
        b)
  tfae_have 1 ↔ 3 := hR
  tfae_have 2 ↔ 3 := hRh
  tfae_finish

end
