/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/GenericFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Mathlib.RingTheory.Finiteness.Descent
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Baire.Lemmas
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Flat.GenericFlatness
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Preliminaries.CommutativeAlgebra.Support.Fiber
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# Generic flatness over a reduced base

* `AlgebraicGeometry.exists_dense_open_flat_finitePresentation`: a morphism of finite type to a
  reduced scheme and a quasi-coherent module of finite type on its source are flat and of finite
  presentation over a dense open of the base.

## References

* [Stacks Project, Tag 052B](https://stacks.math.columbia.edu/tag/052B)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Set PrimeSpectrum
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

/-- If a quotient of `R` is finitely presented as an `R`-module, the complement of its support is
quasi-compact. -/
private theorem cyclic_support_compl_isCompact
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Module.FinitePresentation R A]
    (hcyclic : Function.Surjective (Algebra.linearMap R A)) :
    IsCompact (Module.support R A)ᶜ := by
  have hker : LinearMap.ker (Algebra.linearMap R A) = Module.annihilator R A := by
    ext r
    simp only [LinearMap.mem_ker, Module.mem_annihilator]
    change (algebraMap R A r = 0) ↔ ∀ a : A, r • a = 0
    constructor
    · intro hr a
      rw [Algebra.smul_def, hr, zero_mul]
    · intro hr
      simpa [Algebra.smul_def] using hr 1
  have hAnn : (Module.annihilator R A).FG := by
    have h := (Module.FinitePresentation.fg_ker_iff
      (Algebra.linearMap R A) hcyclic).mpr inferInstance
    rwa [hker] at h
  have hsupp : Module.support R A =
      PrimeSpectrum.zeroLocus (Module.annihilator R A : Set R) := by
    rw [Module.support_eq_zeroLocus]
  exact (support_isClosed_and_compl_isCompact_of_eq_zeroLocus_FG
    (R := R) (M := A) hAnn hsupp).2

/-- The base change of a quotient `B ⧸ I` to a `B`-algebra `C` is a quotient of `C`. -/
private theorem tensor_quotient_algebraMap_surjective
    {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    (I : Ideal B) :
    Function.Surjective (Algebra.linearMap C (C ⊗[B] (B ⧸ I))) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c q =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨algebraMap B C b * c, ?_⟩
    have htmul : c ⊗ₜ[B] Ideal.Quotient.mk I b =
        (algebraMap B C b * c) ⊗ₜ[B] (1 : B ⧸ I) := by
      rw [show Ideal.Quotient.mk I b = b • (1 : B ⧸ I) by
        change algebraMap B (B ⧸ I) b = _
        exact Algebra.algebraMap_eq_smul_one b]
      rw [TensorProduct.tmul_smul]
      change (b • c) ⊗ₜ[B] (1 : B ⧸ I) = _
      rw [Algebra.smul_def]
    rw [htmul]
    exact Algebra.TensorProduct.algebraMap_apply _
  | add z z' hz hz' =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨d, rfl⟩ := hz'
    exact ⟨c + d, map_add (Algebra.linearMap C (C ⊗[B] (B ⧸ I))) c d⟩

/-- If the base change of `B ⧸ I` to `C` is finitely presented as a `C`-module, the complement of
its support is quasi-compact. -/
private theorem tensor_quotient_support_compl_isCompact
    {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    (I : Ideal B) [Module.FinitePresentation C (C ⊗[B] (B ⧸ I))] :
    IsCompact (Module.support C (C ⊗[B] (B ⧸ I)))ᶜ :=
  cyclic_support_compl_isCompact (R := C) (A := C ⊗[B] (B ⧸ I))
    (tensor_quotient_algebraMap_surjective I)

/-- If `B ⧸ I` is of finite presentation and free after inverting `a`, the complement of the support
of its localization is quasi-compact. -/
private theorem affineOverlap_localized_support_compl_isCompact
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal B) (a : R)
    (h : Algebra.IsFinitePresentationFreeAway R B (B ⧸ I) a) :
    IsCompact (Module.support
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)))
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) ⊗[B]
        (B ⧸ I)))ᶜ := by
  let C := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  have : Module.FinitePresentation C (C ⊗[B] (B ⧸ I)) := h.2.1
  exact tensor_quotient_support_compl_isCompact I

/-- If `M` over `B` is of finite presentation and free after inverting `a`, so is `B` over itself.
-/
private theorem isFinitePresentationFreeAway_self
    {R B M : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module B M] {a : R}
    (h : Algebra.IsFinitePresentationFreeAway R B M a) :
    Algebra.IsFinitePresentationFreeAway R B B a := by
  let Bf := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  let e := (Algebra.TensorProduct.rid B Bf Bf).toLinearEquiv.symm
  have : Module.Free (Localization.Away a) Bf := h.2.2.1
  exact ⟨h.1, Module.FinitePresentation.of_equiv e, h.2.2.1,
    Module.Free.of_equiv (e.restrictScalars (Localization.Away a))⟩

/-- The localization of `B` at the powers of the image of `a` is the localization at one element. -/
private theorem isLocalization_away_algebraMapSubmonoid
    {R : Type*} (B : Type*) [CommRing R] [CommRing B] [Algebra R B] (a : R) :
    IsLocalization.Away (algebraMap R B a)
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))) := by
  rw [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers (R := R) (S := B)]
  infer_instance

/-- The spectrum of the localization of `B` at the powers of the image of `a` is an open subscheme
of `Spec B`. -/
private theorem isOpenImmersion_spec_map_localization
    {R : Type*} (B : Type*) [CommRing R] [CommRing B] [Algebra R B] (a : R) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)))))) := by
  rw [Algebra.algebraMapSubmonoid_powers]
  infer_instance

/-- If the ring of an affine open `W` of `X` over an affine open `V` of `S` is of finite
presentation and free after inverting `a ∈ Γ(S, V)`, the ring map of the corresponding basic opens
is of finite presentation and flat. -/
private theorem affineGood_basicOpen_ringHom_properties
    {X S : Scheme.{u}} (f : X ⟶ S) (V : S.affineOpens) (W : X.affineOpens)
    (hWV : W.1 ≤ f ⁻¹ᵁ V.1) (a : Γ(S, V.1))
    (h : letI : Algebra Γ(S, V.1) Γ(X, W.1) :=
        (f.appLE V.1 W.1 hWV).hom.toAlgebra
      Algebra.IsFinitePresentationFreeAway Γ(S, V.1) Γ(X, W.1) (Γ(X, W.1)) a) :
    RingHom.FinitePresentation
        (f.appLE (S.basicOpen a)
          (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a))
          (by simp [Scheme.Hom.appLE])).hom ∧
      RingHom.Flat
        (f.appLE (S.basicOpen a)
          (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a))
          (by simp [Scheme.Hom.appLE])).hom := by
  let g := (f.appLE V.1 W.1 hWV).hom
  let : Algebra Γ(S, V.1) Γ(X, W.1) := g.toAlgebra
  let A := Localization.Away a
  let Bf := Localization (Algebra.algebraMapSubmonoid Γ(X, W.1) (Submonoid.powers a))
  have : IsLocalization.Away a Γ(S, S.basicOpen a) := V.2.isLocalization_basicOpen a
  have : IsLocalization.Away (g a) Bf := isLocalization_away_algebraMapSubmonoid _ a
  have : IsLocalization.Away (g a) Γ(X, X.basicOpen (g a)) := W.2.isLocalization_basicOpen (g a)
  have key {P : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
      (hP : RingHom.RespectsIso P) (hA : P (IsLocalization.Away.map A Bf g a)) :
      P (IsLocalization.Away.map Γ(S, S.basicOpen a) Γ(X, X.basicOpen (g a)) g a) :=
    (hP.isLocalization_away_iff _ _ g a).mp ((hP.isLocalization_away_iff A Bf g a).mpr hA)
  rw [IsAffineOpen.appLE_eq_away_map f V.2 W.2 hWV a]
  have : Algebra.FinitePresentation A Bf := h.1
  have : Module.Free A Bf := h.2.2.1
  exact ⟨key RingHom.finitePresentation_respectsIso
      (RingHom.finitePresentation_algebraMap.mpr inferInstance),
    key RingHom.Flat.respectsIso (RingHom.flat_algebraMap_iff.mpr inferInstance)⟩

/-- The complement of the preimage of an affine open in the spectrum of the ring of another one is
closed. -/
private theorem isClosed_affineOverlap_compl
    {X : Scheme.{u}} (U V : X.affineOpens) :
    IsClosed (Set.univ \ U.2.fromSpec ⁻¹' (V.1 : Set X)) := by
  rw [Set.sdiff_eq, Set.univ_inter]
  exact (V.1.2.preimage U.2.fromSpec.continuous).isClosed_compl

/-- An ideal of `Γ(X, U)` that defines the complement of `V` in the affine open `U`. -/
private noncomputable def affineOverlapIdeal
    {X : Scheme.{u}} (U V : X.affineOpens) : Ideal Γ(X, U.1) := by
  exact (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp (isClosed_affineOverlap_compl U V)
    |>.choose

/-- The preimage of `V` in the spectrum of `Γ(X, U)` is the complement of the support of the
quotient by `affineOverlapIdeal U V`. -/
private theorem affineOverlap_preimage_eq_support_compl
    {X : Scheme.{u}} (U V : X.affineOpens) :
    U.2.fromSpec ⁻¹' (V.1 : Set X) =
      (Module.support Γ(X, U.1)
        (Γ(X, U.1) ⧸ affineOverlapIdeal U V))ᶜ := by
  let f := U.2.fromSpec
  let Z : Set (PrimeSpectrum Γ(X, U.1)) := Set.univ \ f ⁻¹' (V.1 : Set X)
  have hZ : IsClosed Z := isClosed_affineOverlap_compl U V
  have hzero : Z = PrimeSpectrum.zeroLocus (affineOverlapIdeal U V : Set Γ(X, U.1)) := by
    dsimp [affineOverlapIdeal]
    exact (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ |>.choose_spec
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, ← hzero]
  ext x
  change x ∈ f ⁻¹' (V.1 : Set X) ↔ x ∉ Z
  constructor
  · intro hx hdiff
    exact hdiff.2 (Set.mem_preimage.mpr hx)
  · intro hx
    by_contra hnot
    exact hx ⟨Set.mem_univ _, hnot⟩

section

/-- The spectrum of a localization of `Γ(X, W)` at `a` has the basic open of `a` as its image in
`X`. -/
private theorem range_localized_affineChart
    {X : Scheme.{u}} (W : X.affineOpens) (a : Γ(X, W.1))
    (C : Type u) [CommRing C] [Algebra Γ(X, W.1) C] [IsLocalization.Away a C] :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1) C)) ≫ W.2.fromSpec) =
      (X.basicOpen a : Set X) := by
  have hcomp : Set.range (W.2.fromSpec ∘ PrimeSpectrum.comap (algebraMap Γ(X, W.1) C)) =
      W.2.fromSpec '' Set.range (PrimeSpectrum.comap (algebraMap Γ(X, W.1) C)) :=
    Set.range_comp _ _
  have hrange : Set.range (PrimeSpectrum.comap (algebraMap Γ(X, W.1) C)) =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, W.1))) :=
    PrimeSpectrum.localization_away_comap_range C a
  have himage : W.2.fromSpec '' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, W.1))) =
      (X.basicOpen a : Set X) :=
    congrArg (fun O : X.Opens => (O : Set X)) (W.2.fromSpec_image_basicOpen a)
  change Set.range (W.2.fromSpec ∘ PrimeSpectrum.comap (algebraMap Γ(X, W.1) C)) = _
  exact (hcomp.trans (congrArg (fun t => W.2.fromSpec '' t) hrange)).trans himage

/-- If the quotient by `affineOverlapIdeal W W'` is of finite presentation and free after inverting
`a`, the intersection of the basic open of `a` in `W` with `W'` is quasi-compact. -/
private theorem affineOverlap_basicOpen_inter_isCompact
    {X S : Scheme.{u}} (f : X ⟶ S) (V : S.affineOpens) (W W' : X.affineOpens)
    (hWV : W.1 ≤ f ⁻¹ᵁ V.1) (a : Γ(S, V.1))
    (h : letI := (f.appLE V.1 W.1 hWV).hom.toAlgebra
      Algebra.IsFinitePresentationFreeAway Γ(S, V.1) Γ(X, W.1)
        (Γ(X, W.1) ⧸ affineOverlapIdeal W W') a) :
    IsCompact ((X.basicOpen ((f.appLE V.1 W.1 hWV).hom a) : Set X) ∩ W'.1) := by
  let R := Γ(S, V.1)
  let B := Γ(X, W.1)
  let : Algebra R B := (f.appLE V.1 W.1 hWV).hom.toAlgebra
  let C := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  let I := affineOverlapIdeal W W'
  have : IsLocalization.Away ((f.appLE V.1 W.1 hWV).hom a) C :=
    isLocalization_away_algebraMapSubmonoid B a
  let j : Spec (CommRingCat.of C) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ W.2.fromSpec
  have hcomp : IsCompact (Module.support C (C ⊗[B] (B ⧸ I)))ᶜ :=
    affineOverlap_localized_support_compl_isCompact I a h
  have hsupp : Module.support C (C ⊗[B] (B ⧸ I)) =
      PrimeSpectrum.comap (algebraMap B C) ⁻¹' Module.support B (B ⧸ I) :=
    Module.support_tensorProduct_eq_preimage_comap
  have hoverlap : (Module.support B (B ⧸ I))ᶜ = W.2.fromSpec ⁻¹' (W'.1 : Set X) :=
    (affineOverlap_preimage_eq_support_compl W W').symm
  have hpre : (Module.support C (C ⊗[B] (B ⧸ I)))ᶜ = j ⁻¹' (W'.1 : Set X) :=
    (congrArg compl hsupp).trans
      (congrArg (PrimeSpectrum.comap (algebraMap B C) ⁻¹' ·) hoverlap)
  have hrange : Set.range j = (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a) : Set X) :=
    range_localized_affineChart W ((f.appLE V.1 W.1 hWV).hom a) C
  have heq : j '' (Module.support C (C ⊗[B] (B ⧸ I)))ᶜ =
      (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a) : Set X) ∩ W'.1 :=
    (congrArg (j '' ·) hpre).trans <| Set.image_preimage_eq_inter_range.trans <|
      (congrArg ((W'.1 : Set X) ∩ ·) hrange).trans (Set.inter_comm _ _)
  exact heq ▸ hcomp.image j.continuous

/-- An open covered by affine opens with quasi-compact pairwise intersections is quasi-separated. -/
private theorem isQuasiSeparated_of_affine_cover
    {X : Scheme.{u}} {T : X.Opens} {ι : Type*} (W : ι → X.Opens)
    (hW : ∀ i, IsAffineOpen (W i)) (hcover : ⨆ i, W i = T)
    (hinter : ∀ i j, IsCompact ((W i : Set X) ∩ W j)) :
    IsQuasiSeparated (T : Set X) := by
  let W' : ι → T.toScheme.Opens := fun i => T.ι ⁻¹ᵁ W i
  have hle (i : ι) : W i ≤ T := hcover ▸ le_iSup W i
  have himage (i : ι) : T.ι ''ᵁ W' i = W i := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (hle i)]
  have haff (i : ι) : IsAffineOpen (W' i) :=
    T.ι.isAffineOpen_iff_of_isOpenImmersion.mp (by rw [himage]; exact hW i)
  have hcov : IsOpenCover W' := by
    rw [IsOpenCover]
    apply top_unique
    intro x _
    have hx : T.ι x ∈ ⨆ i, W i := hcover.symm ▸ x.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have hcomp (i j : ι) : IsCompact ((W' i : Set T) ∩ W' j) := by
    rw [T.ι.isOpenEmbedding.isEmbedding.isCompact_iff]
    have heq : T.ι '' ((W' i : Set T) ∩ W' j) = (W i : Set X) ∩ W j := by
      rw [Set.image_inter T.ι.isOpenEmbedding.injective]
      change (T.ι ''ᵁ W' i : Set X) ∩ (T.ι ''ᵁ W' j : Set X) = _
      rw [himage, himage]
    rw [heq]
    exact hinter i j
  exact (isQuasiSeparated_iff_quasiSeparatedSpace _ T.2).mpr
    (Scheme.quasiSeparatedSpace_of_isOpenCover W' hcov haff hcomp)

/-- Let affine opens `W` cover the preimage of an affine open `V` of the base. If the quotients by
the ideals of their pairwise intersections are of finite presentation and free after inverting `a`,
the preimage of the basic open of `a` is quasi-separated. -/
private theorem affineGood_preimage_isQuasiSeparated
    {X S : Scheme.{u}} (f : X ⟶ S) (V : S.affineOpens)
    (s : Set X.affineOpens) (hcover : f ⁻¹ᵁ V.1 = ⨆ W ∈ s, W.1)
    (a : Γ(S, V.1))
    (hgood : ∀ (W W' : X.affineOpens) (hW : W ∈ s) (_ : W' ∈ s),
      let hWV : W.1 ≤ f ⁻¹ᵁ V.1 := by
        rw [hcover]; exact le_iSup_of_le W (le_iSup_of_le hW le_rfl)
      letI := (f.appLE V.1 W.1 hWV).hom.toAlgebra
      Algebra.IsFinitePresentationFreeAway Γ(S, V.1) Γ(X, W.1)
        (Γ(X, W.1) ⧸ affineOverlapIdeal W W') a) :
    IsQuasiSeparated (f ⁻¹ᵁ S.basicOpen a : Set X) := by
  let e (W : s) : W.1.1 ≤ f ⁻¹ᵁ V.1 := by
    rw [hcover]; exact le_iSup_of_le W.1 (le_iSup_of_le W.2 le_rfl)
  let W (i : s) : X.Opens := X.basicOpen ((f.appLE V.1 i.1.1 (e i)).hom a)
  have hW (i : s) : W i = i.1.1 ⊓ f ⁻¹ᵁ S.basicOpen a := by
    dsimp [W, Scheme.Hom.appLE]
    rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen]
  apply isQuasiSeparated_of_affine_cover W (fun i => i.1.2.basicOpen _)
  · simp only [hW, ← iSup_inf_eq]
    rw [iSup_subtype, ← hcover, inf_eq_right.mpr]
    exact Scheme.Hom.preimage_mono f (S.basicOpen_le a)
  · intro i j
    have heq : (W i : Set X) ∩ W j = (W i : Set X) ∩ j.1.1 := by
      rw [hW i, hW j]
      ext x
      simp only [Opens.coe_inf, Set.mem_inter_iff]
      tauto
    rw [heq]
    exact affineOverlap_basicOpen_inter_isCompact f V i.1 j.1 (e i) a
      (hgood i.1 j.1 i.2 j.2)

end

/-- Let `R` be reduced, and let `B i` be finitely many `R`-algebras of finite type with finite
modules `M i`. There is a dense open of `Spec R` that is a union of basic opens of elements after
whose inversion all `B i` and `M i` are of finite presentation and free. -/
private theorem exists_dense_open_common_good
    {R : Type u} [CommRing R] [_root_.IsReduced R] {ι : Type*} [Finite ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, Algebra.FiniteType R (B i)]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module (B i) (M i)]
    [∀ i, Module.Finite (B i) (M i)] :
    ∃ W : Set (PrimeSpectrum R), IsOpen W ∧ Dense W ∧ ∀ x ∈ W, ∃ a : R, x ∈ basicOpen a ∧
      (basicOpen a : Set (PrimeSpectrum R)) ⊆ W ∧
        ∀ i, Algebra.IsFinitePresentationFreeAway R (B i) (M i) a := by
  cases nonempty_fintype ι
  choose U hUo hUd hU using fun i =>
    Algebra.exists_isOpen_dense_isFinitePresentationFreeAway (R := R) (S := B i) (M := M i)
  have hfin : (Set.range U).Finite := Set.finite_range U
  refine ⟨⋂₀ Set.range U, hfin.isOpen_sInter (Set.forall_mem_range.mpr hUo),
    hfin.dense_sInter (Set.forall_mem_range.mpr hUo) (Set.forall_mem_range.mpr hUd), fun x hx => ?_⟩
  choose a hxa haU ha using fun i => hU i x (Set.mem_sInter.mp hx _ ⟨i, rfl⟩)
  refine ⟨∏ i, a i, x.asIdeal.primeCompl.prod_mem fun i _ => hxa i, ?_,
    fun i => (ha i).of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  rintro y hy _ ⟨i, rfl⟩
  exact haU i fun h => hy (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h)

/-- The sections of a quasi-coherent module of finite type over an affine open form a finite module.
-/
private lemma moduleFinite_sections_on_affine
    {S : Scheme.{u}} (F : S.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (U : S.affineOpens) : Module.Finite Γ(S, U.1) Γ(F, U.1) := by
  let R := Γ(S, U.1)
  let f := U.2.fromSpec
  have : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  let F' := F.restrict f
  have hPull : ((Scheme.Modules.pullback f).obj F).IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom F
  have : ((Scheme.Modules.pullback f).obj F).IsFiniteType := hPull
  have : F'.IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((Scheme.Modules.restrictFunctorIsoPullback f).app F).symm
  have : F'.IsQuasicoherent := by infer_instance
  let M : ModuleCat R := AlgebraicGeometry.moduleSpecΓFunctor.obj F'
  have htilde : (tilde M).IsFiniteType := by
    have hiso : IsIso (F'.fromTildeΓ) :=
      (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ F').mp inferInstance
    have : IsIso (F'.fromTildeΓ) := hiso
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} (asIso F'.fromTildeΓ).symm
  have : Module.Finite R M := (AlgebraicGeometry.tilde_isFiniteType_iff M).mp htilde
  let e := affineSectionsLinearEquiv F U.2
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R M
  let q' : (Fin n → R) →ₗ[R] Γ(F, U.1) := e.toLinearMap.comp q
  have hq' : Function.Surjective q' := e.surjective.comp hq
  exact Module.Finite.of_surjective q' hq'

/-- Extension of scalars of a module is the tensor product. -/
private noncomputable def moduleExtendScalarsTensorEquiv
    {B Bf : Type u} [CommRing B] [CommRing Bf] [Algebra B Bf]
    (N : ModuleCat.{u} (CommRingCat.of B)) :
    let Nf := (ModuleCat.extendScalars (algebraMap B Bf)).obj N
    (Nf : Type u) ≃ₗ[Bf] Bf ⊗[B] (N : Type u) := by
  let A : Type u := (ModuleCat.restrictScalars (algebraMap B Bf)).obj (ModuleCat.of Bf Bf)
  let : Module Bf (A ⊗[B] (N : Type u)) :=
    inferInstanceAs (Module Bf ((ModuleCat.extendScalars (algebraMap B Bf)).obj N : Type u))
  let eB : A ≃ₗ[B] Bf :=
    { AddEquiv.refl Bf with
      map_smul' := fun r x => (Algebra.smul_def (R := B) (A := Bf) r x).symm }
  let e := TensorProduct.congr eB (LinearEquiv.refl B N)
  have key : ∀ (c : Bf) (w : A ⊗[B] (N : Type u)), e (c • w) = c • e w := by
    intro c w
    induction w using TensorProduct.inductionOn with
    | tmul r n => rfl
    | add w w' hw hw' => rw [smul_add, map_add, map_add, smul_add, hw, hw']
  exact { e.toAddEquiv with map_smul' := key }

/-- The pullback of a quasi-coherent module on the spectrum of `B` to the spectrum of `C` is the
module of the extension of scalars of its global sections. -/
private noncomputable def pullbackIsoTildeExtendScalars {B C : CommRingCat.{u}} (φ : B ⟶ C)
    (G : (Spec B).Modules) [G.IsQuasicoherent] :
    (Scheme.Modules.pullback (Spec.map φ)).obj G ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj G)) :=
  ((Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso G.fromTildeΓ)).symm ≪≫
    (AlgebraicGeometry.pullbackTildeIso B C φ).app (moduleSpecΓFunctor.obj G)

/-- If a `B`-module is of finite presentation and free after inverting `a`, the pullback of its
quasi-coherent module to the localization is of finite presentation. -/
private theorem affineGood_pullback_finitePresentation
    {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module B M] (a : R)
    (h : Algebra.IsFinitePresentationFreeAway R B M a)
    (G : (Spec (CommRingCat.of B)).Modules) [G.IsQuasicoherent]
    (eN : (AlgebraicGeometry.moduleSpecΓFunctor.obj G : Type u) ≃ₗ[B] M) :
    let Bf := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap B Bf)))).obj G).IsFinitePresentation := by
  let Bf := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  let N := moduleSpecΓFunctor.obj G
  let Nf : ModuleCat (CommRingCat.of Bf) := (ModuleCat.extendScalars (algebraMap B Bf)).obj N
  let e : (Nf : Type u) ≃ₗ[Bf] Bf ⊗[B] M := (moduleExtendScalarsTensorEquiv N).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Bf Bf) eN)
  have : Module.FinitePresentation Bf (Bf ⊗[B] M) := h.2.1
  have hNf : Module.FinitePresentation (CommRingCat.of Bf) Nf :=
    Module.FinitePresentation.of_equiv e.symm
  exact (SheafOfModules.isFinitePresentation (Spec (CommRingCat.of Bf)).ringCatSheaf).prop_of_iso
    (pullbackIsoTildeExtendScalars (CommRingCat.ofHom (algebraMap B Bf)) G).symm
    ((AlgebraicGeometry.tilde_isFinitePresentation_iff Nf).2 hNf)


/-- The preimage of an affine open under a quasi-compact morphism is a finite union of affine opens.
-/
private theorem exists_finite_affine_cover_preimage
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] (V : S.affineOpens) :
    ∃ s : Set X.affineOpens, s.Finite ∧
      f ⁻¹ᵁ V.1 = ⨆ U ∈ s, (U : X.Opens) := by
  have hcompact : IsCompact (f ⁻¹' (V.1 : Set S)) := f.isCompact_preimage V.2.isCompact
  have hopen : IsOpen (f ⁻¹' (V.1 : Set S)) := V.1.2.preimage f.continuous
  obtain ⟨s, hs, hcover⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hcompact, hopen⟩
  refine ⟨s, hs, ?_⟩
  apply SetLike.coe_injective
  simpa only [Scheme.Hom.coe_preimage, Opens.coe_iSup] using hcover

/-- Finitely many affine opens that cover the preimage of an affine open `V` of the base, with a
dense open of the spectrum of `Γ(S, V)` on which their rings, the sections of `F` and the quotients
that define their pairwise intersections are locally of finite presentation and free. -/
private structure AffineCommonGoodData
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (V : S.affineOpens) where
  charts : Set X.affineOpens
  charts_finite : charts.Finite
  charts_cover : f ⁻¹ᵁ V.1 = ⨆ U ∈ charts, (U : X.Opens)
  goodLocus : Set (PrimeSpectrum Γ(S, V.1))
  goodLocus_open : IsOpen goodLocus
  goodLocus_dense : Dense goodLocus
  goodAt : ∀ x, x ∈ goodLocus → ∃ a : Γ(S, V.1), x ∈ basicOpen a ∧
    (basicOpen a : Set (PrimeSpectrum Γ(S, V.1))) ⊆ goodLocus ∧
    (∀ (U : X.affineOpens) (hU : U ∈ charts),
      let hUV : U.1 ≤ f ⁻¹ᵁ V.1 := by
        rw [charts_cover]
        exact le_iSup_of_le U (le_iSup_of_le hU le_rfl)
      letI : Algebra Γ(S, V.1) Γ(X, U.1) :=
        (f.appLE V.1 U.1 hUV).hom.toAlgebra
      Algebra.IsFinitePresentationFreeAway Γ(S, V.1)
        Γ(X, U.1) Γ(F, U.1) a) ∧
    (∀ (U U' : X.affineOpens) (hU : U ∈ charts) (_hU' : U' ∈ charts),
      let hUV : U.1 ≤ f ⁻¹ᵁ V.1 := by
        rw [charts_cover]
        exact le_iSup_of_le U (le_iSup_of_le hU le_rfl)
      letI : Algebra Γ(S, V.1) Γ(X, U.1) :=
        (f.appLE V.1 U.1 hUV).hom.toAlgebra
      Algebra.IsFinitePresentationFreeAway Γ(S, V.1)
        Γ(X, U.1) (Γ(X, U.1) ⧸ affineOverlapIdeal U U') a)

/-- For every affine open `V` of the base there are affine opens and a dense open as in
`AffineCommonGoodData`. -/
private theorem exists_dense_open_affine_common_good
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (V : S.affineOpens) :
    Nonempty (AffineCommonGoodData f F V) := by
  obtain ⟨s, hs, hcover⟩ := exists_finite_affine_cover_preimage f V
  have : Finite s := hs
  have hUV (i : s) : i.1.1 ≤ f ⁻¹ᵁ V.1 := by
    rw [hcover]
    exact le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)
  let (i : s) : Algebra Γ(S, V.1) Γ(X, i.1.1) := (f.appLE V.1 i.1.1 (hUV i)).hom.toAlgebra
  have (i : s) : Algebra.FiniteType Γ(S, V.1) Γ(X, i.1.1) :=
    f.finiteType_appLE V.2 i.1.2 (hUV i)
  have (i : s) : Module.Finite Γ(X, i.1.1) Γ(F, i.1.1) := moduleFinite_sections_on_affine F i.1
  obtain ⟨W₁, ho₁, hd₁, h₁⟩ := exists_dense_open_common_good (R := Γ(S, V.1))
    (fun i : s => Γ(X, i.1.1)) (fun i => Γ(F, i.1.1))
  obtain ⟨W₂, ho₂, hd₂, h₂⟩ := exists_dense_open_common_good (R := Γ(S, V.1))
    (fun i : s × s => Γ(X, i.1.1.1)) (fun i => Γ(X, i.1.1.1) ⧸ affineOverlapIdeal i.1.1 i.2.1)
  refine ⟨{
    charts := s
    charts_finite := hs
    charts_cover := hcover
    goodLocus := W₁ ∩ W₂
    goodLocus_open := ho₁.inter ho₂
    goodLocus_dense := hd₁.inter_of_isOpen_left hd₂ ho₁
    goodAt := fun x hx => ?_ }⟩
  obtain ⟨a, hxa, haW, ha⟩ := h₁ x hx.1
  obtain ⟨b, hxb, hbW, hb⟩ := h₂ x hx.2
  refine ⟨a * b, x.asIdeal.primeCompl.mul_mem hxa hxb, fun y hy => ?_,
    fun U hU => (ha ⟨U, hU⟩).of_dvd (dvd_mul_right a b),
    fun U U' hU hU' => (hb ⟨⟨U, hU⟩, ⟨U', hU'⟩⟩).of_dvd (dvd_mul_left b a)⟩
  exact ⟨haW fun h => hy (Ideal.mul_mem_right b _ h), hbW fun h => hy (Ideal.mul_mem_left _ a h)⟩

/-- A choice of `AffineCommonGoodData` for an affine open of the base. -/
private noncomputable def affineCommonGoodDataChoice
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (V : S.affineOpens) :
    AffineCommonGoodData f F V :=
  Classical.choice (exists_dense_open_affine_common_good f F V)

/-- The dense open chosen for an affine open of the base, as an open of the base. -/
private noncomputable def affineCommonGoodChartOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (V : S.affineOpens) : S.Opens := by
  let : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  exact V.2.fromSpec ''ᵁ
    ⟨(affineCommonGoodDataChoice f F V).goodLocus,
      (affineCommonGoodDataChoice f F V).goodLocus_open⟩

/-- The union of the opens chosen for the affine opens of the base. -/
private noncomputable def affineCommonGoodOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] : S.Opens :=
  ⨆ V : S.affineOpens, affineCommonGoodChartOpen f F V

/-- The open `affineCommonGoodOpen f F` is dense. -/
private theorem affineCommonGoodOpen_dense
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Dense (affineCommonGoodOpen f F : Set S) := by
  rw [dense_iff_inter_open]
  intro O hO hOne
  obtain ⟨y, hy⟩ := hOne
  obtain ⟨Vset, hVaff, hyV, hVO⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hy hO
  obtain ⟨V₀, hVeq⟩ := hVaff
  let V : S.affineOpens := ⟨V₀, hVeq.1⟩
  have hVaff' : IsAffineOpen V.1 := V.2
  have hyV' : y ∈ (V.1 : Set S) := hVeq.2 ▸ hyV
  have hVO' : (V.1 : Set S) ⊆ O := hVeq.2.symm ▸ hVO
  let D := affineCommonGoodDataChoice f F V
  have hrange : Set.range hVaff'.fromSpec = (V.1 : Set S) := by
    rw [← Scheme.Hom.coe_opensRange, hVaff'.opensRange_fromSpec]
  obtain ⟨p, hp⟩ := Set.mem_range.mp (hrange.symm ▸ hyV')
  obtain ⟨q, hq⟩ := D.goodLocus_dense.inter_open_nonempty Set.univ isOpen_univ
    ⟨p, Set.mem_univ p⟩
  have hqV : hVaff'.fromSpec q ∈ (V.1 : Set S) := hrange ▸ Set.mem_range_self q
  have hqO : hVaff'.fromSpec q ∈ O := hVO' hqV
  have hqGoodOpen : hVaff'.fromSpec q ∈ affineCommonGoodOpen f F := by
    change hVaff'.fromSpec q ∈ (⨆ W : S.affineOpens,
      affineCommonGoodChartOpen f F W : S.Opens)
    exact Opens.mem_iSup.mpr ⟨V, by
      change hVaff'.fromSpec q ∈ affineCommonGoodChartOpen f F V
      exact ⟨q, hq.2, rfl⟩⟩
  exact ⟨hVaff'.fromSpec q, ⟨hqO, hqGoodOpen⟩⟩

/-- A point lies in `affineCommonGoodOpen f F` if and only if it lies in the open chosen for some
affine open. -/
private theorem mem_affineCommonGoodOpen_iff
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (y : S) :
    y ∈ affineCommonGoodOpen f F ↔
      ∃ V : S.affineOpens, ∃ p : PrimeSpectrum Γ(S, V.1),
        V.2.fromSpec p = y ∧ p ∈ (affineCommonGoodDataChoice f F V).goodLocus := by
  change y ∈ (⨆ V : S.affineOpens, affineCommonGoodChartOpen f F V : S.Opens) ↔ _
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨V, ⟨p, hp, rfl⟩⟩
    exact ⟨V, p, rfl, hp⟩
  · rintro ⟨V, p, rfl, hp⟩
    exact ⟨V, p, hp, rfl⟩

/-- Every point of `affineCommonGoodOpen f F` has a basic open neighbourhood on which the rings and
modules of the choice are of finite presentation and free. -/
private theorem exists_affine_common_good_at_mem
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] {y : S}
    (hy : y ∈ affineCommonGoodOpen f F) :
    ∃ (V : S.affineOpens) (p : PrimeSpectrum Γ(S, V.1)),
      V.2.fromSpec p = y ∧
      ∃ a : Γ(S, V.1), p ∈ basicOpen a ∧
        (basicOpen a : Set (PrimeSpectrum Γ(S, V.1))) ⊆
          (affineCommonGoodDataChoice f F V).goodLocus ∧
        (∀ (U : X.affineOpens) (hU : U ∈ (affineCommonGoodDataChoice f F V).charts),
          let hUV : U.1 ≤ f ⁻¹ᵁ V.1 := by
            rw [(affineCommonGoodDataChoice f F V).charts_cover]
            exact le_iSup_of_le U (le_iSup_of_le hU le_rfl)
          letI : Algebra Γ(S, V.1) Γ(X, U.1) :=
            (f.appLE V.1 U.1 hUV).hom.toAlgebra
          Algebra.IsFinitePresentationFreeAway Γ(S, V.1)
            Γ(X, U.1) Γ(F, U.1) a) ∧
        (∀ (U U' : X.affineOpens)
          (hU : U ∈ (affineCommonGoodDataChoice f F V).charts)
          (_hU' : U' ∈ (affineCommonGoodDataChoice f F V).charts),
          let hUV : U.1 ≤ f ⁻¹ᵁ V.1 := by
            rw [(affineCommonGoodDataChoice f F V).charts_cover]
            exact le_iSup_of_le U (le_iSup_of_le hU le_rfl)
          letI : Algebra Γ(S, V.1) Γ(X, U.1) :=
            (f.appLE V.1 U.1 hUV).hom.toAlgebra
          Algebra.IsFinitePresentationFreeAway Γ(S, V.1)
            Γ(X, U.1) (Γ(X, U.1) ⧸ affineOverlapIdeal U U') a) := by
  obtain ⟨V, p, hpy, hp⟩ := (mem_affineCommonGoodOpen_iff f F y).mp hy
  exact ⟨V, p, hpy, (affineCommonGoodDataChoice f F V).goodAt p hp⟩

section

/-- The preimage of a quasi-separated set under an open embedding is quasi-separated. -/
private theorem isQuasiSeparated_preimage_of_isOpenEmbedding
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {j : A → B} (hj : Topology.IsOpenEmbedding j) {T : Set B}
    (hT : IsQuasiSeparated T) : IsQuasiSeparated (j ⁻¹' T) := by
  intro V W hVT hVo hVc hWT hWo hWc
  rw [hj.isEmbedding.isCompact_iff, Set.image_inter hj.injective]
  exact hT _ _ (Set.image_subset_iff.mpr hVT) (hj.isOpenMap _ hVo)
    (hVc.image hj.continuous) (Set.image_subset_iff.mpr hWT)
    (hj.isOpenMap _ hWo) (hWc.image hj.continuous)

/-- Being quasi-separated is Zariski local on the target. -/
private theorem isZariskiLocalAtTarget_quasiSeparated :
    IsZariskiLocalAtTarget @QuasiSeparated :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat

/-- The restriction of `f` over `affineCommonGoodOpen f F` is quasi-separated. -/
private theorem affineCommonGoodOpen_quasiSeparated
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    QuasiSeparated (f.resLE (affineCommonGoodOpen f F)
      (f ⁻¹ᵁ affineCommonGoodOpen f F) le_rfl) := by
  let U := affineCommonGoodOpen f F
  let g := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have := isZariskiLocalAtTarget_quasiSeparated
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @QuasiSeparated)
  intro y
  obtain ⟨V, p, hpy, a, hpa, _, _, hgood⟩ :=
    exists_affine_common_good_at_mem f F (y := U.ι y) y.2
  let O : U.toScheme.Opens := U.ι ⁻¹ᵁ S.basicOpen a
  have hy : y ∈ O := by
    change U.ι y ∈ S.basicOpen a
    rw [← hpy, ← V.2.fromSpec_image_basicOpen]
    exact ⟨p, hpa, rfl⟩
  refine ⟨O, hy, ?_⟩
  have hqs := affineGood_preimage_isQuasiSeparated f V
    (affineCommonGoodDataChoice f F V).charts
    (affineCommonGoodDataChoice f F V).charts_cover a hgood
  have hqs' : IsQuasiSeparated (g ⁻¹ᵁ O : Set (f ⁻¹ᵁ U).toScheme) := by
    have ht := isQuasiSeparated_preimage_of_isOpenEmbedding
      (f ⁻¹ᵁ U).ι.isOpenEmbedding hqs
    convert ht using 1
    ext x
    have hx : (g x).1 = f x.1 := Scheme.Hom.coe_resLE_apply f le_rfl x
    change (g x).1 ∈ S.basicOpen a ↔ f x.1 ∈ S.basicOpen a
    exact iff_of_eq (congrArg (fun z : S => z ∈ S.basicOpen a) hx)
  have : QuasiSeparatedSpace (g ⁻¹ᵁ O).toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (g ⁻¹ᵁ O).2).mp hqs'
  infer_instance

end

/-- For a ring map `A → B`, a quasi-coherent module on `Spec B` with global sections flat over `A`
is flat over `Spec A`. -/
private theorem flatOver_spec_of_flat_sections
    {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (G : (Spec B).Modules) [G.IsQuasicoherent]
    (h : letI : Module A (moduleSpecΓFunctor.obj G) := Module.compHom _ φ.hom
      Module.Flat A (moduleSpecΓFunctor.obj G)) :
    AlgebraicGeometry.IsFlatOver (Spec.map φ).toLRSHom.toShHom G := by
  let g := Spec.map φ
  let N := moduleSpecΓFunctor.obj G
  let R := Γ(Spec A, ⊤)
  let : Algebra R A := (Scheme.ΓSpecIso A).hom.hom.toAlgebra
  let : Module A N := Module.compHom _ φ.hom
  let : Module R N := Module.compHom _ (Scheme.ΓSpecIso A).hom.hom
  have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom))
  have : Module.Flat A N := h
  have : Module.Flat R N := Module.Flat.trans R A N
  apply ((AlgebraicGeometry.isFlatOver_tfae g G).out 4 1).mp
  refine ⟨PUnit.{u+1}, fun _ => ⊤, by simp [IsOpenCover], fun _ => isAffineOpen_top _, fun _ =>
    ⟨PUnit.{u+1}, fun _ => ⊤, by simp, fun _ => isAffineOpen_top _, fun _ => ?_⟩⟩
  let : Module R Γ(G, ⊤) := Module.compHom _ (g.appLE ⊤ ⊤ (by simp)).hom
  let e : N ≃ₗ[R] Γ(G, ⊤) :=
    { AddEquiv.refl _ with
      map_smul' := by
        intro r m
        have heq : (Scheme.ΓSpecIso B).inv (φ.hom ((Scheme.ΓSpecIso A).hom r)) = g.appTop r := by
          change (((Scheme.ΓSpecIso A).hom ≫ φ ≫ (Scheme.ΓSpecIso B).inv) r) = _
          rw [Scheme.ΓSpecIso_inv_naturality φ, Iso.hom_inv_id_assoc]
        change @SMul.smul Γ(Spec B, ⊤) Γ(G, ⊤) inferInstance
          ((Scheme.ΓSpecIso B).inv (φ.hom ((Scheme.ΓSpecIso A).hom r))) m = _
        rw [heq]
        rfl }
  exact (Module.Flat.equiv_iff e).mp inferInstance

/-- If a `B`-module is of finite presentation and free after inverting `a ∈ R`, the pullback of its
quasi-coherent module to the localization is flat over the localization of `R` at `a`. -/
private theorem affineGood_pullback_flat
    {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module B M] (a : R)
    (h : Algebra.IsFinitePresentationFreeAway R B M a)
    (G : (Spec (CommRingCat.of B)).Modules) [G.IsQuasicoherent]
    (eN : (moduleSpecΓFunctor.obj G : Type u) ≃ₗ[B] M) :
    let C := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
    AlgebraicGeometry.IsFlatOver
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) C))).toLRSHom.toShHom
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj G) := by
  let A := Localization.Away a
  let C := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  let φ : CommRingCat.of B ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap B C)
  let ψ : CommRingCat.of A ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap A C)
  have : IsOpenImmersion (Spec.map φ) := isOpenImmersion_spec_map_localization B a
  let N := moduleSpecΓFunctor.obj G
  let N' := (ModuleCat.extendScalars (algebraMap B C)).obj N
  let H := (Scheme.Modules.pullback (Spec.map φ)).obj G
  have : H.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of C)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).app G) inferInstance
  let e' : ((moduleSpecΓFunctor (R := CommRingCat.of C)).obj H : Type u) ≃ₗ[C] N' :=
    (moduleSpecΓFunctor.mapIso (pullbackIsoTildeExtendScalars φ G) ≪≫
      ((tilde.toTildeΓNatIso (R := CommRingCat.of C)).app N').symm).toLinearEquiv
  let e'' : N' ≃ₗ[C] C ⊗[B] M := (moduleExtendScalarsTensorEquiv N).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) eN)
  let : Module A (moduleSpecΓFunctor.obj H) := Module.compHom _ ψ.hom
  let : Module A (C ⊗[B] M) := Module.compHom _ ψ.hom
  have : IsScalarTower A C (moduleSpecΓFunctor.obj H) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A C (C ⊗[B] M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Free A (C ⊗[B] M) := h.2.2.2
  let eA : ((moduleSpecΓFunctor.obj H : Type u)) ≃ₗ[A] (C ⊗[B] M) :=
    { (e'.trans e'').toAddEquiv with
      map_smul' := fun r x => (e'.trans e'').map_smul (ψ.hom r) x }
  exact flatOver_spec_of_flat_sections ψ H ((Module.Flat.equiv_iff eA).mpr inferInstance)

/-- Every point over `affineCommonGoodOpen f F` has an affine open neighbourhood `W` over an affine
open `V` such that the ring of `W` and the sections of `F` are of finite presentation and free after
inverting some `a ∈ Γ(S, V)`. -/
private theorem exists_affine_good_neighborhood
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (x : (f ⁻¹ᵁ affineCommonGoodOpen f F).toScheme) :
    ∃ (V : S.affineOpens) (W : X.affineOpens) (hWV : W.1 ≤ f ⁻¹ᵁ V.1)
      (a : Γ(S, V.1)),
      S.basicOpen a ≤ affineCommonGoodOpen f F ∧
      x.1 ∈ X.basicOpen ((f.appLE V.1 W.1 hWV).hom a) ∧
      (letI := (f.appLE V.1 W.1 hWV).hom.toAlgebra
       Algebra.IsFinitePresentationFreeAway Γ(S, V.1) Γ(X, W.1) Γ(F, W.1) a) := by
  obtain ⟨V, p, hpy, a, hpa, hsub, hgood, _⟩ :=
    exists_affine_common_good_at_mem f F (y := f x.1) x.2
  have hybasic : f x.1 ∈ S.basicOpen a := by
    rw [← hpy, ← V.2.fromSpec_image_basicOpen]
    exact ⟨p, hpa, rfl⟩
  have hyV : f x.1 ∈ V.1 := S.basicOpen_le a hybasic
  let D := affineCommonGoodDataChoice f F V
  have hxV : x.1 ∈ f ⁻¹ᵁ V.1 := hyV
  rw [D.charts_cover] at hxV
  obtain ⟨W, hx⟩ := Opens.mem_iSup.mp hxV
  obtain ⟨hW, hxW⟩ := Opens.mem_iSup.mp hx
  have hWV : W.1 ≤ f ⁻¹ᵁ V.1 := by
    rw [D.charts_cover]
    exact le_iSup_of_le W (le_iSup_of_le hW le_rfl)
  refine ⟨V, W, hWV, a, ?_, ?_, hgood W hW⟩
  · rw [← V.2.fromSpec_image_basicOpen]
    rintro _ ⟨q, hq, rfl⟩
    exact le_iSup (fun V => affineCommonGoodChartOpen f F V) V ⟨q, hsub hq, rfl⟩
  · simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact ⟨hxW, hybasic⟩

/-- Let `W ⊆ X` and `V ⊆ S` be affine opens with `f(W) ⊆ V`. On the spectra of the localizations of
`Γ(X, W)` and `Γ(S, V)` at `a ∈ Γ(S, V)` the morphism `f` is given by the ring map between them. -/
private lemma spec_localization_comp_eq
    {X S : Scheme.{u}} (f : X ⟶ S) (V : S.affineOpens) (W : X.affineOpens)
    (hWV : W.1 ≤ f ⁻¹ᵁ V.1) (a : Γ(S, V.1)) :
    letI : Algebra Γ(S, V.1) Γ(X, W.1) := (f.appLE V.1 W.1 hWV).hom.toAlgebra
    letI C := Localization (Algebra.algebraMapSubmonoid Γ(X, W.1) (Submonoid.powers a))
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.1) C)) ≫ W.2.fromSpec) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) C)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) (Localization.Away a))) ≫
          V.2.fromSpec := by
  let : Algebra Γ(S, V.1) Γ(X, W.1) := (f.appLE V.1 W.1 hWV).hom.toAlgebra
  let C := Localization (Algebra.algebraMapSubmonoid Γ(X, W.1) (Submonoid.powers a))
  have h : f.appLE V.1 W.1 hWV ≫ CommRingCat.ofHom (algebraMap Γ(X, W.1) C) =
      CommRingCat.ofHom (algebraMap Γ(S, V.1) (Localization.Away a)) ≫
        CommRingCat.ofHom (algebraMap (Localization.Away a) C) := by
    ext r
    change algebraMap Γ(X, W.1) C (algebraMap Γ(S, V.1) Γ(X, W.1) r) =
      algebraMap (Localization.Away a) C (algebraMap Γ(S, V.1) (Localization.Away a) r)
    simp only [← IsScalarTower.algebraMap_apply]
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f V.2 W.2 hWV, ← Spec.map_comp_assoc, h,
    Spec.map_comp_assoc]

/-- Let `j₀` and `i₀` be open immersions with `j₀ ≫ f = q ≫ i₀`, the image of `i₀` in the open `U`
of the target of `f`. They factor through the preimage of `U` and `U`, compatibly with the
restriction of `f`. -/
private lemma exists_lift_preimage
    {X S Y T : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) (j₀ : Y ⟶ X) (i₀ : T ⟶ S) (q : Y ⟶ T)
    [IsOpenImmersion j₀] [IsOpenImmersion i₀] (hcomm : j₀ ≫ f = q ≫ i₀)
    (hU : Set.range i₀ ⊆ (U : Set S)) :
    ∃ (j : Y ⟶ (f ⁻¹ᵁ U).toScheme) (i : T ⟶ U.toScheme), IsOpenImmersion j ∧ IsOpenImmersion i ∧
      j ≫ (f ⁻¹ᵁ U).ι = j₀ ∧ j ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl = q ≫ i := by
  have hjU : Set.range j₀ ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (j₀ ≫ f) z ∈ U
    rw [hcomm]
    exact hU ⟨q z, rfl⟩
  have hiU : Set.range i₀ ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  refine ⟨IsOpenImmersion.lift _ j₀ hjU, IsOpenImmersion.lift _ i₀ hiU, inferInstance,
    inferInstance, IsOpenImmersion.lift_fac _ _ _, (cancel_mono U.ι).mp ?_⟩
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι, IsOpenImmersion.lift_fac_assoc, hcomm,
    Category.assoc, IsOpenImmersion.lift_fac]

/-- For a commutative square `j ≫ i = p ≫ q` with open immersions `i` and `q`, the pullback along
`j` of the restriction of `F` along `i` is the pullback along `p` of its restriction along `q`. -/
private noncomputable def pullbackRestrictIso
    {X Y T Z : Scheme.{u}} (i : T ⟶ X) (q : Z ⟶ X) [IsOpenImmersion i] [IsOpenImmersion q]
    (j : Y ⟶ T) (p : Y ⟶ Z) (h : j ≫ i = p ≫ q) (F : X.Modules) :
    (Scheme.Modules.pullback j).obj (F.restrict i) ≅
      (Scheme.Modules.pullback p).obj (F.restrict q) :=
  (Scheme.Modules.pullback j).mapIso ((Scheme.Modules.restrictFunctorIsoPullback i).app F) ≪≫
    (Scheme.Modules.pullbackComp j i).app F ≪≫ (Scheme.Modules.pullbackCongr h).app F ≪≫
    ((Scheme.Modules.pullbackComp p q).app F).symm ≪≫
    (Scheme.Modules.pullback p).mapIso ((Scheme.Modules.restrictFunctorIsoPullback q).app F).symm

/-- Every point over `affineCommonGoodOpen f F` has an open neighbourhood on which `F` is of finite
presentation and flat over the base. -/
private theorem exists_openImmersion_sheaf_good
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (x : (f ⁻¹ᵁ affineCommonGoodOpen f F).toScheme) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ (f ⁻¹ᵁ affineCommonGoodOpen f F).toScheme),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
      AlgebraicGeometry.IsFlatOver
        (j ≫ f.resLE (affineCommonGoodOpen f F)
          (f ⁻¹ᵁ affineCommonGoodOpen f F) le_rfl).toLRSHom.toShHom
        ((Scheme.Modules.pullback j).obj (F.restrict (f ⁻¹ᵁ affineCommonGoodOpen f F).ι)) ∧
      ((Scheme.Modules.pullback j).obj
        (F.restrict (f ⁻¹ᵁ affineCommonGoodOpen f F).ι)).IsFinitePresentation := by
  let U := affineCommonGoodOpen f F
  obtain ⟨V, W, hWV, a, haU, hx, hgood⟩ := exists_affine_good_neighborhood f F x
  let : Algebra Γ(S, V.1) Γ(X, W.1) := (f.appLE V.1 W.1 hWV).hom.toAlgebra
  let C := Localization (Algebra.algebraMapSubmonoid Γ(X, W.1) (Submonoid.powers a))
  let φ : Γ(X, W.1) ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap Γ(X, W.1) C)
  let q := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) C))
  have : IsLocalization.Away ((f.appLE V.1 W.1 hWV).hom a) C :=
    isLocalization_away_algebraMapSubmonoid _ a
  have : IsOpenImmersion (Spec.map φ) := isOpenImmersion_spec_map_localization _ a
  have : IsOpenImmersion W.2.fromSpec := W.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  obtain ⟨j, i, _, _, hj, heq⟩ := exists_lift_preimage f U (Spec.map φ ≫ W.2.fromSpec) _ q
    (spec_localization_comp_eq f V W hWV a)
    ((range_localized_affineChart V a (Localization.Away a)).trans_subset haU)
  let G := F.restrict W.2.fromSpec
  let H := (Scheme.Modules.pullback (Spec.map φ)).obj G
  let e := pullbackRestrictIso (f ⁻¹ᵁ U).ι W.2.fromSpec j (Spec.map φ) hj F
  refine ⟨Spec (CommRingCat.of C), j, inferInstance, ?_, fun z => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (range_localized_affineChart W _ C).ge hx
    exact ⟨z, (f ⁻¹ᵁ U).ι.isOpenEmbedding.injective
      ((congrArg (fun t : Spec (CommRingCat.of C) ⟶ X => t z) hj).trans hz)⟩
  · have hflat : AlgebraicGeometry.IsFlatOver q.toLRSHom.toShHom H :=
      affineGood_pullback_flat a hgood G (affineSectionsLinearEquiv F W.2)
    have hc := (AlgebraicGeometry.isFlatOver_comp_iff_of_etale q i H).mpr hflat
    rw [← heq] at hc
    exact (isFlatOverAt_iff_of_moduleIso (j ≫ _).toLRSHom.toShHom e z).mpr (hc z)
  · exact (SheafOfModules.isFinitePresentation
      (Spec (CommRingCat.of C)).ringCatSheaf).prop_of_iso e.symm
        (affineGood_pullback_finitePresentation a hgood G (affineSectionsLinearEquiv F W.2))

/-- Over `affineCommonGoodOpen f F` the module `F` is of finite presentation and flat over the base.
-/
private theorem affineCommonGoodOpen_sheaf_properties
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    AlgebraicGeometry.IsFlatOver
      (f.resLE (affineCommonGoodOpen f F) (f ⁻¹ᵁ affineCommonGoodOpen f F) le_rfl).toLRSHom.toShHom
      (F.restrict (f ⁻¹ᵁ affineCommonGoodOpen f F).ι) ∧
    (F.restrict (f ⁻¹ᵁ affineCommonGoodOpen f F).ι).IsFinitePresentation := by
  classical
  let U := affineCommonGoodOpen f F
  let g := f.resLE U (f ⁻¹ᵁ U) le_rfl
  let G := F.restrict (f ⁻¹ᵁ U).ι
  let Y (x : (f ⁻¹ᵁ U).toScheme) := (exists_openImmersion_sheaf_good f F x).choose
  let j (x : (f ⁻¹ᵁ U).toScheme) : Y x ⟶ (f ⁻¹ᵁ U).toScheme :=
    (exists_openImmersion_sheaf_good f F x).choose_spec.choose
  have hs (x : (f ⁻¹ᵁ U).toScheme) :=
    (exists_openImmersion_sheaf_good f F x).choose_spec.choose_spec
  have : ∀ x, IsOpenImmersion (j x) := fun x => (hs x).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := (hs x).2.1
    have ht := (AlgebraicGeometry.isFlatOverAt_iff_modulePullback_isFlatOverAt
      (j x) g G z (Flat.stalkMap (j x) z)).mpr ((hs x).2.2.1 z)
    change AlgebraicGeometry.IsFlatOverAt g.toLRSHom.toShHom G ((j x) z) at ht
    have hz' : (j x) z = x := hz
    rwa [hz'] at ht
  · let 𝒰 : (f ⁻¹ᵁ U).toScheme.OpenCover := Scheme.Cover.mkOfCovers
      (f ⁻¹ᵁ U).toScheme Y j (fun x => ⟨x, (hs x).2.1⟩) (fun x => (hs x).1)
    let 𝒱 : (f ⁻¹ᵁ U).toScheme.Cover Scheme.fpqcPrecoverage :=
      { 𝒰.toPreZeroHypercover with
        mem₀ := Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀ }
    exact AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover G 𝒱 (fun x => (hs x).2.2.2)

/-- Let `Q` be a property of ring maps preserved by localization at one element and by composition
with such localizations of the target. If `Q` holds for the ring map of `f` on affine open
neighbourhoods of `x` and its image, it holds for the restriction of `f` over an open `U` on some
affine open neighbourhoods. -/
private theorem exists_resLE_appLE_of_appLE
    {X S : Scheme.{u}} {Q : ∀ {R T : Type u} [CommRing R] [CommRing T],
      (R →+* T) → Prop}
    (hPa : RingHom.StableUnderCompositionWithLocalizationAwayTarget Q)
    (hPl : RingHom.LocalizationAwayPreserves Q)
    (f : X ⟶ S) (U : S.Opens) (x : f ⁻¹ᵁ U)
    (U₂ : S.affineOpens) (V₂ : X.affineOpens)
    (hx₂ : (x : X) ∈ V₂.1) (e₂ : V₂.1 ≤ f ⁻¹ᵁ U₂.1)
    (h₂ : Q (f.appLE U₂ V₂ e₂).hom) :
    ∃ (U' : U.toScheme.affineOpens) (V' : (f ⁻¹ᵁ U).toScheme.affineOpens)
      (_ : x ∈ V'.1) (e' : V'.1 ≤ (f.resLE U (f ⁻¹ᵁ U) le_rfl) ⁻¹ᵁ U'.1),
      Q ((f.resLE U (f ⁻¹ᵁ U) le_rfl).appLE U' V' e').hom := by
  let iS : U.toScheme ⟶ S := U.ι
  let iX : (f ⁻¹ᵁ U).toScheme ⟶ X := (f ⁻¹ᵁ U).ι
  let V₁ : X.Opens := f ⁻¹ᵁ U
  obtain ⟨A, B, hA, hB, hxB, e, hAB⟩ :=
    exists_affineOpens_le_appLE_of_appLE (X := X) (Y := S) hPa hPl (x := (x : X))
      (U₁ := U) (U₂ := U₂) (V₁ := V₁) (V₂ := V₂) x.2 hx₂ e₂ h₂ x.2
  have hA' : A.1 ≤ iS.opensRange := by
    simpa [iS, Scheme.Opens.opensRange_ι] using hA
  have hB' : B.1 ≤ iX.opensRange := by
    simpa [iX, Scheme.Opens.opensRange_ι] using hB
  let A' : U.toScheme.affineOpens :=
    (IsOpenImmersion.affineOpensEquiv iS).symm ⟨A, hA'⟩
  let B' : (f ⁻¹ᵁ U).toScheme.affineOpens :=
    (IsOpenImmersion.affineOpensEquiv iX).symm ⟨B, hB'⟩
  have himageA : iS ''ᵁ A'.1 = A.1 := by
    have h := (IsOpenImmersion.affineOpensEquiv iS).apply_symm_apply ⟨A, hA'⟩
    have h' := congrArg (fun Z : S.affineOpens => Z.1) (congrArg Subtype.val h)
    simpa [A', IsOpenImmersion.affineOpensEquiv] using h'
  have himageB : iX ''ᵁ B'.1 = B.1 := by
    have h := (IsOpenImmersion.affineOpensEquiv iX).apply_symm_apply ⟨B, hB'⟩
    have h' := congrArg (fun Z : X.affineOpens => Z.1) (congrArg Subtype.val h)
    simpa [B', IsOpenImmersion.affineOpensEquiv] using h'
  have e' : B'.1 ≤ (f.resLE U (f ⁻¹ᵁ U) le_rfl) ⁻¹ᵁ A'.1 :=
    (Scheme.Hom.le_resLE_preimage_iff f le_rfl A'.1 B'.1).2
      (by rw [himageB, himageA]; exact e)
  have hxB' : x ∈ B'.1 := hxB
  refine ⟨A', B', hxB', e', ?_⟩
  rw [Scheme.Hom.resLE_appLE]
  exact (f.appLE_congr e himageA.symm himageB.symm (fun k => Q k.hom)).mp hAB

/-- Let `Q` be a property of ring maps as in `exists_resLE_appLE_of_appLE` that follows from
flatness and finite presentation. Then `Q` holds for the restriction of `f` over
`affineCommonGoodOpen f F` on some affine open neighbourhoods of every point. -/
private theorem exists_resLE_appLE_of_good_neighborhood
    {X S : Scheme.{u}} {Q : ∀ {R T : Type u} [CommRing R] [CommRing T],
      (R →+* T) → Prop}
    (hPa : RingHom.StableUnderCompositionWithLocalizationAwayTarget Q)
    (hPl : RingHom.LocalizationAwayPreserves Q)
    (f : X ⟶ S) [IsReduced S] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (x : (f ⁻¹ᵁ affineCommonGoodOpen f F).toScheme)
    (hQ : ∀ (V : S.affineOpens) (W : X.affineOpens) (hWV : W.1 ≤ f ⁻¹ᵁ V.1) (a : Γ(S, V.1)),
      RingHom.FinitePresentation (f.appLE (S.basicOpen a)
        (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a)) (by simp [Scheme.Hom.appLE])).hom ∧
      RingHom.Flat (f.appLE (S.basicOpen a)
        (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a)) (by simp [Scheme.Hom.appLE])).hom →
      Q (f.appLE (S.basicOpen a)
        (X.basicOpen ((f.appLE V.1 W.1 hWV).hom a)) (by simp [Scheme.Hom.appLE])).hom) :
    ∃ (U' : (affineCommonGoodOpen f F).toScheme.affineOpens)
      (V' : (f ⁻¹ᵁ affineCommonGoodOpen f F).toScheme.affineOpens)
      (_ : x ∈ V'.1) (e' : V'.1 ≤ (f.resLE (affineCommonGoodOpen f F)
        (f ⁻¹ᵁ affineCommonGoodOpen f F) le_rfl) ⁻¹ᵁ U'.1),
      Q ((f.resLE (affineCommonGoodOpen f F)
        (f ⁻¹ᵁ affineCommonGoodOpen f F) le_rfl).appLE U' V' e').hom := by
  obtain ⟨V, W, hWV, a, _, hx, hgood⟩ := exists_affine_good_neighborhood f F x
  let := (f.appLE V.1 W.1 hWV).hom.toAlgebra
  exact exists_resLE_appLE_of_appLE hPa hPl f _ x ⟨S.basicOpen a, V.2.basicOpen _⟩
    ⟨X.basicOpen ((f.appLE V.1 W.1 hWV).hom a), W.2.basicOpen _⟩ hx (by simp [Scheme.Hom.appLE])
    (hQ V W hWV a (affineGood_basicOpen_ringHom_properties f V W hWV a
      (isFinitePresentationFreeAway_self hgood)))

/-- **Stacks 052B.** Let `f : X ⟶ S` be a morphism of finite type with `S` reduced and `F` a
quasi-coherent module of finite type on `X`. There is a dense open of `S` over which `f` is flat and
of finite presentation and `F` is flat over the base and of finite presentation. -/
@[stacks 052B, ega "IV 8.9.4" "more general"]
public theorem exists_dense_open_flat_finitePresentation
    {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ U : S.Opens,
      Dense (U : Set S) ∧
        Flat (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∧
        AlgebraicGeometry.FinitePresentation (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∧
        AlgebraicGeometry.IsFlatOver
          (f.resLE U (f ⁻¹ᵁ U) le_rfl).toLRSHom.toShHom
          (F.restrict (f ⁻¹ᵁ U).ι) ∧
        (F.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation := by
  let hfl := RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    (RingHom.Flat.propertyIsLocal.HoldsForLocalizationAway RingHom.Flat.containsIdentities)
  refine ⟨_, affineCommonGoodOpen_dense f F, ?_, ?_,
    (affineCommonGoodOpen_sheaf_properties f F).1,
    (affineCommonGoodOpen_sheaf_properties f F).2⟩
  · rw [HasRingHomProperty.iff_exists_appLE (P := @Flat) hfl.1]
    intro x
    exact exists_resLE_appLE_of_good_neighborhood hfl.2
      RingHom.Flat.propertyIsLocal.localizationAwayPreserves f F x fun _ _ _ _ h => h.2
  · refine ⟨?_, ?_, affineCommonGoodOpen_quasiSeparated f F⟩
    · have hfp := RingHom.finitePresentation_stableUnderComposition
        |>.stableUnderCompositionWithLocalizationAway
          RingHom.finitePresentation_holdsForLocalizationAway
      rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
        (Q := RingHom.FinitePresentation) hfp.left]
      intro x
      exact exists_resLE_appLE_of_good_neighborhood hfp.2
        RingHom.finitePresentation_isLocal.localizationAwayPreserves f F x fun _ _ _ _ h => h.1
    · rw [Scheme.Hom.resLE_eq_morphismRestrict]
      infer_instance

end AlgebraicGeometry
