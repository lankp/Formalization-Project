/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
import Preliminaries.DerivedCategories.Embedding.ExtendMap
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locality of Tor amplitude

Tor amplitude is a local condition. A complex of `R`-modules has Tor amplitude in `[a, b]` as soon
as it does so after localisation at each member of a family generating the unit ideal; it may
equally be tested after a faithfully flat base change, or prime by prime.

Except in `hasTorAmplitude_of_faithfullyFlat`, Tor amplitude is the projective-resolution predicate
`DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude` of Stacks 0DJF: the vanishing of
`Hⁱ(K ⊗ P)` for `P` a chosen projective resolution of the test module, for test modules in the
ring's own universe. `hasTorAmplitude_of_faithfullyFlat` is stated for the certified derived Tor
amplitude `DCAG.TorAmplitude.HasTorAmplitude` of Stacks 0652. The two agree at a bounded
above complex of flat modules (`hasTorAmplitude_iff_hasTorAmplitude0DJF`).

## Main definitions

* `DCAG.TorAmplitude.HasTorAmplitudeAt`: Tor amplitude of the localisation of a complex of
  `B`-modules at a prime of `B`, measured over the corresponding localisation of `A`.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitude_iff_localized_at_primes_iff_maximals`: Tor amplitude
  over `A` of a complex of `B`-modules may be tested at all primes, or at all maximal ideals, of
  `B`, Stacks 0B67.

## Implementation notes

Localisation of a complex is termwise extension of scalars, to `Localization.Away` for a principal
cover and to `Localization.AtPrime` for a prime; this computes the derived localisation because
localisation is flat. The family in Stacks 066N is a finite list of elements generating the unit
ideal; here it is an arbitrary set spanning the unit ideal.

## References

* [Stacks Project, Tag 066N](https://stacks.math.columbia.edu/tag/066N)
* [Stacks Project, Tag 068S](https://stacks.math.columbia.edu/tag/068S)
* [Stacks Project, Tag 0B67](https://stacks.math.columbia.edu/tag/0B67)
-/

open CategoryTheory Limits MonoidalCategory

namespace DCAG.TorAmplitude

universe u

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## Flat base change of derived-tensor cohomology -/

/-- Extension of scalars along a flat ring map is additive, preserves finite limits and homology,
and preserves projective objects. -/
private theorem extendScalars_instances_of_flat
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] :
    letI F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
    F.Additive ∧ PreservesFiniteLimits F ∧ F.PreservesHomology ∧ F.PreservesProjectiveObjects := by
  have h1 : (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).left_adjoint_additive
  have h2 : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
  exact ⟨h1, h2, Functor.preservesHomologyOfExact _,
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))⟩

/-! ## Faithfully flat descent -/

/-- Restriction of scalars along a flat ring map preserves a Tor-amplitude bound: this is the
projective-resolution form of Stacks 066J. -/
private theorem hasTorAmplitude_restrictScalars_of_flat
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (L : CochainComplex (ModuleCat.{u} S) ℤ) (a b : ℤ)
    (h : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude L a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap R S)).obj L) a b := by
  intro M i hi
  let G := ModuleCat.extendScalars (algebraMap R S)
  let P := ProjectiveResolution.of M
  obtain ⟨_, _, _, _⟩ := extendScalars_instances_of_flat R S
  let Q : ProjectiveResolution (G.obj M) := G.mapProjectiveResolution P
  let ee := FaithfullyFlat.homotopyEquivExtendDownNat (ProjectiveResolution.homotopyEquiv
    (ProjectiveResolution.of (G.obj M)) Q)
  let te := TotalTensorComplex.tensorHomotopyEquiv (HomotopyEquiv.refl L) ee
  let em := (HomologicalComplex.mapHomologicalComplexExtendIso G P.complex
    ComplexShape.embeddingDownNat).symm
  let eS := (te.toHomologyIso i).trans
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso ((tensorLeft L).mapIso em.symm))
  rw [← (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyARestrictIso R S L M
    i).isZero_iff,
    DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff]
  exact (h (G.obj M) i hi).of_iso eS.symm

/-! ## Localisation -/

/-- The projective resolution of `Y` given by a projective resolution of `X` and an isomorphism
`X ≅ Y`, with the isomorphism composed into the augmentation map. -/
private noncomputable def projectiveResolutionOfIso {C : Type*} [Category C] [Abelian C]
    {X Y : C} (P : ProjectiveResolution X) (e : X ≅ Y) : ProjectiveResolution Y where
  complex := P.complex
  projective := P.projective
  π := P.π ≫ (ChainComplex.single₀ C).map e.hom
  quasiIso := by
    have : IsIso ((ChainComplex.single₀ C).map e.hom) :=
      (ChainComplex.single₀ C).map_isIso e.hom
    infer_instance

/-- Derived-tensor cohomology only depends on the isomorphism class of the test module. -/
private theorem derivedTensorHomology_congr_module
    {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {M N : ModuleCat.{u} R} (e : M ≅ N) (i : ℤ) :
    Nonempty (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology K M i ≅
      DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology K N i) := by
  let h : HomotopyEquiv (ProjectiveResolution.of M).complex
      (ProjectiveResolution.of N).complex :=
    ProjectiveResolution.homotopyEquiv (ProjectiveResolution.of M)
      (projectiveResolutionOfIso (ProjectiveResolution.of N) e.symm)
  exact ⟨(TotalTensorComplex.tensorHomotopyEquiv (HomotopyEquiv.refl K)
    (FaithfullyFlat.homotopyEquivExtendDownNat h)).toHomologyIso i⟩

/-- A module over a localisation `S` of `R` is its own base change along `R → S`. -/
private noncomputable def extendRestrictLocalizationSelfIso
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (P : Submonoid R) [IsLocalization P S] (N : ModuleCat.{u} S) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
      ((ModuleCat.restrictScalars (algebraMap R S)).obj N) ≅ N := by
  let N' := (ModuleCat.restrictScalars (algebraMap R S)).obj N
  let _ : Module S (N' : Type u) := inferInstanceAs (Module S (N : Type u))
  let _ : IsScalarTower R S (N' : Type u) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact LinearEquiv.toModuleIso ((DCAG.TorAmplitude.FaithfullyFlat.extendScalarsCarrierEquiv
    R S N').trans
    (IsLocalization.moduleLid P S (N' : Type u)))

/-- The `S`-module lift of derived-tensor cohomology against an `R`-module `M` is the
derived-tensor cohomology against the base change of `M`. -/
private theorem derivedTensorHomologyA_extend_iso
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (C : CochainComplex (ModuleCat.{u} S) ℤ) (M : ModuleCat.{u} R) (i : ℤ) :
    Nonempty (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyA R S C M i ≅
      DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology C
        ((ModuleCat.extendScalars (algebraMap R S)).obj M) i) := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := ModuleCat.extendScalars (algebraMap R S)
  obtain ⟨_, _, _, _⟩ := extendScalars_instances_of_flat R S
  let Q := F.mapProjectiveResolution (ProjectiveResolution.of M)
  let ePQ := FaithfullyFlat.homotopyEquivExtendDownNat
    (ProjectiveResolution.homotopyEquiv Q (ProjectiveResolution.of (F.obj M)))
  let eMap := (HomologicalComplex.mapHomologicalComplexExtendIso F
    (ProjectiveResolution.of M).complex ComplexShape.embeddingDownNat).symm
  exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i).mapIso
      ((tensorLeft C).mapIso eMap) ≪≫
      (TotalTensorComplex.tensorHomotopyEquiv
        (HomotopyEquiv.refl C) ePQ).toHomologyIso i⟩

/-- Restriction of scalars along a localisation detects Tor amplitude: if the restriction of a
complex of `S`-modules to `R` has Tor amplitude in `[a, b]`, so has the complex itself. -/
private theorem hasTorAmplitude_of_restrictScalars_isLocalization
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (P : Submonoid R) [IsLocalization P S]
    (C : CochainComplex (ModuleCat.{u} S) ℤ) (a b : ℤ)
    (h : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap R S)).obj C) a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude C a b := by
  have : Module.Flat R S := IsLocalization.flat S P
  intro N i hi
  let M := (ModuleCat.restrictScalars (algebraMap R S)).obj N
  obtain ⟨e1⟩ := derivedTensorHomology_congr_module C
    (extendRestrictLocalizationSelfIso R S P N).symm i
  obtain ⟨e2⟩ := derivedTensorHomologyA_extend_iso R S C M i
  refine (e1.trans e2.symm).isZero_iff.mpr ?_
  rw [← DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff (algebraMap R S),
    (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyARestrictIso R S C M
      i).isZero_iff]
  exact h M i hi

/-- Tor amplitude is invariant under isomorphism of complexes. -/
private theorem hasTorAmplitude_of_isoComplex {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ L) (a b : ℤ)
    (h : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude K a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude L a b :=
  fun M i hi => (h M i hi).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      ((tensorRight (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M)).mapIso e)).symm

/-- The localisation of a complex of `B`-modules at a prime `q` of `B` has Tor amplitude in
`[a, b]` over `A_p`, where `p = q ∩ A` is the inverse image of `q` in `A`. -/
public abbrev HasTorAmplitudeAt (A : Type u) {B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (K : CochainComplex (ModuleCat.{u} B) ℤ) (q : Ideal B) [q.IsPrime]
    (a b : ℤ) : Prop :=
  letI : Algebra (Localization.AtPrime (q.under A)) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver (q.under A) q
  DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
    ((CochainComplex.restrictScalars
      (algebraMap (Localization.AtPrime (q.under A)) (Localization.AtPrime q))).obj
      ((CochainComplex.extendScalars (algebraMap B (Localization.AtPrime q))).obj K)) a b

/-- The scalar-tower comparison on complexes: restriction along `A → B_q` is restriction along
`A → A_p` after restriction along `A_p → B_q`. -/
private noncomputable def restrictTowerComplexIso (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (q : Ideal B) [q.IsPrime]
    (X : CochainComplex (ModuleCat.{u} (Localization.AtPrime q)) ℤ) :
    letI : Algebra (Localization.AtPrime (q.under A)) (Localization.AtPrime q) :=
      Localization.AtPrime.algebraOfLiesOver (q.under A) q
    (CochainComplex.restrictScalars (algebraMap A (Localization.AtPrime q))).obj X ≅
      (CochainComplex.restrictScalars
        (algebraMap A (Localization.AtPrime (q.under A)))).obj
        ((CochainComplex.restrictScalars
          (algebraMap (Localization.AtPrime (q.under A)) (Localization.AtPrime q))).obj X) := by
  letI : Algebra (Localization.AtPrime (q.under A)) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver (q.under A) q
  exact (NatIso.mapHomologicalComplex
    (ModuleCat.restrictScalarsComp'
      (algebraMap A (Localization.AtPrime (q.under A)))
      (algebraMap (Localization.AtPrime (q.under A)) (Localization.AtPrime q))
      (algebraMap A (Localization.AtPrime q))
      (IsScalarTower.algebraMap_eq A (Localization.AtPrime (q.under A))
        (Localization.AtPrime q))) (ComplexShape.up ℤ)).app X

/-- Tor amplitude over `A` passes from `K` to its base change along a flat ring map `B → C`. -/
private theorem hasTorAmplitude_restrictScalars_extendScalars_aux
    (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] [Module.Flat B C]
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ)
    (h : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A B)).obj K) a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A C)).obj
        ((CochainComplex.extendScalars (algebraMap B C)).obj K)) a b := by
  intro M i hi
  have hN : IsZero (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyA A B K M i) := by
    rw [← DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff (algebraMap A B),
      (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyARestrictIso A B K M
        i).isZero_iff]
    exact h M i hi
  refine (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyBIso A B C K M
    i).isZero_iff.mpr ?_
  rw [DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff]
  exact (ModuleCat.extendScalars (algebraMap B C)).map_isZero hN

/-- If the localisation of `K` at a prime `q` of `B`, read over `A`, has Tor amplitude in
`[a, b]`, then it has Tor amplitude in `[a, b]` over `A_{q ∩ A}`. -/
private theorem hasTorAmplitudeAt_of_restrictScalars
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (q : Ideal B) [q.IsPrime] (a b : ℤ)
    (h : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A (Localization.AtPrime q))).obj
        ((CochainComplex.extendScalars (algebraMap B (Localization.AtPrime q))).obj K)) a b) :
    HasTorAmplitudeAt A K q a b := by
  let _ : Algebra (Localization.AtPrime (q.under A)) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver (q.under A) q
  let L := (CochainComplex.extendScalars (algebraMap B (Localization.AtPrime q))).obj K
  refine hasTorAmplitude_of_restrictScalars_isLocalization A
    (Localization.AtPrime (q.under A)) (q.under A).primeCompl _ a b ?_
  exact hasTorAmplitude_of_isoComplex (restrictTowerComplexIso A B q L) a b h

/-- The base change of a `B`-module to `B_q` is its localisation at `q`, as an equivalence of the
underlying types. -/
private noncomputable def extendScalarsLocalizedModuleEquiv
    (B : Type u) [CommRing B] (q : Ideal B) [q.IsPrime] (N : ModuleCat.{u} B) :
    ((ModuleCat.extendScalars (algebraMap B (Localization.AtPrime q))).obj N : Type u) ≃
      LocalizedModule q.primeCompl (N : Type u) :=
  ((DCAG.TorAmplitude.FaithfullyFlat.extendScalarsCarrierEquiv B (Localization.AtPrime q)
    N).trans
    (LocalizedModule.equivTensorProduct q.primeCompl (N : Type u)).symm).toEquiv

/-- Tor amplitude over `A` may be tested at the maximal ideals of `B`. -/
private theorem hasTorAmplitude_of_hasTorAmplitudeAt_maximals
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ)
    (h : ∀ (m : Ideal B) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      HasTorAmplitudeAt A K m a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A B)).obj K) a b := by
  intro M i hi
  let N := DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyA A B K M i
  have hN : IsZero N := by
    rw [ModuleCat.isZero_iff_subsingleton]
    apply Module.subsingleton_of_localization_maximal
      (fun (m : Ideal B) (_ : m.IsMaximal) => LocalizedModule m.primeCompl (N : Type u))
      (fun (m : Ideal B) (_ : m.IsMaximal) =>
        LocalizedModule.mkLinearMap m.primeCompl (N : Type u))
    intro m hm
    let _ : m.IsPrime := hm.isPrime
    let _ : Algebra (Localization.AtPrime (m.under A)) (Localization.AtPrime m) :=
      Localization.AtPrime.algebraOfLiesOver (m.under A) m
    have : Module.Flat A (Localization.AtPrime (m.under A)) :=
      IsLocalization.flat (Localization.AtPrime (m.under A)) (m.under A).primeCompl
    have : Module.Flat B (Localization.AtPrime m) :=
      IsLocalization.flat (Localization.AtPrime m) m.primeCompl
    have hbase : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
        ((CochainComplex.restrictScalars (algebraMap A (Localization.AtPrime m))).obj
          ((CochainComplex.extendScalars
            (algebraMap B (Localization.AtPrime m))).obj K)) a b :=
      hasTorAmplitude_of_isoComplex (restrictTowerComplexIso A B m _).symm a b
        (hasTorAmplitude_restrictScalars_of_flat (R := A)
          (S := Localization.AtPrime (m.under A)) _ a b (h m hm))
    have hz := (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyBIso A B
      (Localization.AtPrime m)
      K M i).isZero_iff.mp (hbase M i hi)
    rw [DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff,
      ModuleCat.isZero_iff_subsingleton] at hz
    exact (extendScalarsLocalizedModuleEquiv B m N).subsingleton_congr.mp hz
  exact (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomologyARestrictIso A B K M
    i).isZero_iff.mp
    ((DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff (algebraMap A B) N).mpr hN)

/-- A complex of `B`-modules has Tor amplitude in `[a, b]` over `A` if and only if its localisation
at every prime ideal `q` of `B` has Tor amplitude in `[a, b]` over `A_{q ∩ A}`; equivalently, it is
enough to test this at every maximal ideal of `B`. -/
@[stacks 0B67]
theorem hasTorAmplitude_iff_localized_at_primes_iff_maximals
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ) :
    (DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
        ((CochainComplex.restrictScalars (algebraMap A B)).obj K) a b ↔
      ∀ (q : Ideal B) [q.IsPrime], HasTorAmplitudeAt A K q a b) ∧
    ((∀ (q : Ideal B) [q.IsPrime], HasTorAmplitudeAt A K q a b) ↔
      ∀ (m : Ideal B) (hm : m.IsMaximal),
        letI : m.IsPrime := hm.isPrime
        HasTorAmplitudeAt A K m a b) := by
  refine ⟨⟨fun h q _ => hasTorAmplitudeAt_of_restrictScalars A B K q a b
      (hasTorAmplitude_restrictScalars_extendScalars_aux A B _ K a b h),
    fun h => hasTorAmplitude_of_hasTorAmplitudeAt_maximals A B K a b fun m _ => h m⟩,
    ⟨fun h m _ => h m, fun h q _ => ?_⟩⟩
  exact hasTorAmplitudeAt_of_restrictScalars A B K q a b
    (hasTorAmplitude_restrictScalars_extendScalars_aux A B _ K a b
      (hasTorAmplitude_of_hasTorAmplitudeAt_maximals A B K a b h))

end

end DCAG.TorAmplitude
