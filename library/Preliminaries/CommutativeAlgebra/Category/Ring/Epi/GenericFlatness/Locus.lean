/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/Epi/GenericFlatness/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Noetherian
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FreeAway
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation
import all Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Noetherian

/-!
# The locus of generic freeness

For a ring map `R → S` and an `S`-module `M` let `U(R → S, M) ⊆ Spec R` be the union of the `D(f)`
over the `f` that satisfy `Algebra.IsFinitePresentationFreeAway R S M f`.

## Main results

* `Algebra.iUnion_basicOpen_isFinitePresentationFreeAway_inter_subset_of_shortExact`: for an exact
  sequence `0 → M₁ → M₂ → M₃ → 0` the locus of `M₂` contains the intersection of those of `M₁` and
  `M₃`.
* `Algebra.image_comap_iUnion_basicOpen_isFinitePresentationFreeAway`:
  `U(R_f → S_f, M_f) = D(f) ∩ U(R → S, M)`.

## References

* [Stacks Project, Tag 051W](https://stacks.math.columbia.edu/tag/051W)
* [Stacks Project, Tag 051X](https://stacks.math.columbia.edu/tag/051X)
-/

@[expose] public section

/-! ### The generic freeness locus -/

section
open PrimeSpectrum TensorProduct

/-! #### Passing to a multiple -/

/-- The canonical model of `B_x` for an element `x` of the base ring `A` is the localization of
`B` away from the image of `x`, its submonoid being the image of the powers of `x`. -/
private theorem isLocalization_away_algebraMapSubmonoid {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (x : A) :
    IsLocalization.Away (algebraMap A B x)
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers x))) := by
  change IsLocalization (Submonoid.powers _) _
  rw [← Submonoid.map_powers]
  exact Localization.isLocalization

/-- If `l : M →ₗ[S] Mf` presents `Mf` as the localization of `M` at `T` and `Sf'` is a localization
of `S` at `T'` through `Sf`, then `Sf' ⊗[Sf] Mf` is the localization of `M` at `T'`, both maps being
base changes. -/
private theorem isLocalizedModule_mk_comp {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] (Sf : Type*) [CommRing Sf] [Algebra S Sf] {Mf : Type*} [AddCommGroup Mf]
    [Module S Mf] [Module Sf Mf] [IsScalarTower S Sf Mf] (Sf' : Type*) [CommRing Sf']
    [Algebra S Sf'] [Algebra Sf Sf'] [IsScalarTower S Sf Sf'] (T T' : Submonoid S)
    [IsLocalization T Sf] [IsLocalization T' Sf'] (l : M →ₗ[S] Mf) [IsLocalizedModule T l] :
    IsLocalizedModule T' (((TensorProduct.mk Sf Sf' Mf 1).restrictScalars S).comp l) :=
  (isLocalizedModule_iff_isBaseChange _ _ _).mpr
    (((isLocalizedModule_iff_isBaseChange T Sf l).mp inferInstance).comp
      (TensorProduct.isBaseChange Sf Mf Sf'))

/-- A unit lies in no prime, so its standard open is everything. This is
`AlgebraicGeometry.Scheme.basicOpen_of_isUnit` on an affine scheme. -/
private theorem basicOpen_of_isUnit {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    basicOpen u = ⊤ := by
  ext p
  simpa using fun hmem ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hmem hu)

/-- If `N` is free over `A` then `B_x ⊗[B] N` is free over `A_x` for every `x : A`: it is the
localization of `N` at the powers of `x`, hence the base change `A_x ⊗[A] N`, and freeness is stable
under base change. -/
private theorem free_tensor_of_free {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N] [Module.Free A N] (x : A) :
    Module.Free (Localization.Away x)
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers x)) ⊗[B] N) := by
  have := isLocalization_away_algebraMapSubmonoid (B := B) x
  have hmk : IsLocalizedModule (Submonoid.powers (algebraMap A B x))
      (TensorProduct.mk B
        (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers x))) N 1) :=
    (isLocalizedModule_iff_isBaseChange _ _ _).mpr (TensorProduct.isBaseChange B N _)
  exact Module.Free.of_equiv
    ((isLocalizedModule_iff_isBaseChange (Submonoid.powers x)
      (Localization (Submonoid.powers x)) _).mp
      (IsLocalizedModule.restrictScalars_powers x (TensorProduct.mk B
        (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers x))) N 1))).equiv

/-- If `B` is of finite presentation and free over `A` and `N` is of finite presentation over `B`
and free over `A`, then every `x : A` satisfies the condition 051U for `A → B` and `N`: all four
properties survive inverting `x`, being stable under the base change along `A → A_x`. -/
theorem Algebra.isFinitePresentationFreeAway_of_finitePresentation_of_free {A B N : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup N] [Module B N] [Module A N]
    [IsScalarTower A B N] [Algebra.FinitePresentation A B] [Module.FinitePresentation B N]
    [Module.Free A B] [Module.Free A N] (x : A) :
    Algebra.IsFinitePresentationFreeAway A B N x :=
  let e : Localization (Submonoid.powers x) ⊗[A] B ≃ₐ[Localization (Submonoid.powers x)]
      Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers x)) :=
    Localization.tensorRightAlgEquiv (Submonoid.powers x) B
  ⟨Algebra.FinitePresentation.equiv e, inferInstance, Module.Free.of_equiv e.toLinearEquiv,
    free_tensor_of_free x⟩

/-- The image of `a` in `R_f` satisfies `Algebra.IsFinitePresentationFreeAway` for `R_f → S_f` and
`M_f` if and only if `f * a` satisfies it for `R → S` and `M`. -/
private theorem isFinitePresentationFreeAway_algebraMap_iff {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] (f a : R)
    (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf]
    (Sf : Type*) [CommRing Sf] [Algebra R Sf] [Algebra S Sf] [Algebra Rf Sf]
      [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
      [IsLocalization.Away (algebraMap R S f) Sf]
    (Mf : Type*) [AddCommGroup Mf] [Module S Mf] [Module Sf Mf] [IsScalarTower S Sf Mf]
    (l : M →ₗ[S] Mf) [IsLocalizedModule (Submonoid.powers (algebraMap R S f)) l] :
    Algebra.IsFinitePresentationFreeAway Rf Sf Mf (algebraMap R Rf a) ↔
      Algebra.IsFinitePresentationFreeAway R S M (f * a) := by
  have tower : IsScalarTower R (Localization.Away (algebraMap R Rf a))
      (Localization (Algebra.algebraMapSubmonoid Sf
        (Submonoid.powers (algebraMap R Rf a)))) := .to₁₃₄ _ Rf _ _
  have ha : IsLocalization.Away (algebraMap S Sf (algebraMap R S a))
      (Localization (Algebra.algebraMapSubmonoid Sf
        (Submonoid.powers (algebraMap R Rf a)))) := by
    rw [← IsScalarTower.algebraMap_apply R S Sf, IsScalarTower.algebraMap_apply R Rf Sf]
    exact isLocalization_away_algebraMapSubmonoid _
  have hfa : IsLocalization.Away (algebraMap R S (f * a))
      (Localization (Algebra.algebraMapSubmonoid Sf
        (Submonoid.powers (algebraMap R Rf a)))) := by
    rw [map_mul]
    exact IsLocalization.Away.mul' Sf _ _ _
  have hl := isLocalizedModule_mk_comp Sf
    (Localization (Algebra.algebraMapSubmonoid Sf (Submonoid.powers (algebraMap R Rf a))))
    (Submonoid.powers (algebraMap R S f)) (Submonoid.powers (algebraMap R S (f * a))) l
  exact (Algebra.isFinitePresentationFreeAway_iff (f * a)
    (Localization.Away (algebraMap R Rf a))
    (Localization (Algebra.algebraMapSubmonoid Sf (Submonoid.powers (algebraMap R Rf a))))
    (Localization (Algebra.algebraMapSubmonoid Sf (Submonoid.powers (algebraMap R Rf a)))
      ⊗[Sf] Mf)
    (((TensorProduct.mk Sf (Localization (Algebra.algebraMapSubmonoid Sf
      (Submonoid.powers (algebraMap R Rf a)))) Mf 1).restrictScalars S).comp l)).symm

/-- If `g : R` satisfies the condition 051U for `R → S` and `M` and `g ∣ h`, then `h` satisfies it
too, since `R_h` is a localization of `R_g`. -/
theorem Algebra.IsFinitePresentationFreeAway.of_dvd {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] {g h : R}
    (hg : Algebra.IsFinitePresentationFreeAway R S M g) (hgh : g ∣ h) :
    Algebra.IsFinitePresentationFreeAway R S M h := by
  obtain ⟨c, rfl⟩ := hgh
  obtain ⟨_, _, _, _⟩ := hg
  have := isLocalization_away_algebraMapSubmonoid (B := S) g
  exact (isFinitePresentationFreeAway_algebraMap_iff g c (Localization.Away g)
    (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers g)))
    (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers g)) ⊗[S] M)
    (TensorProduct.mk S
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers g))) M 1)).mp
    (Algebra.isFinitePresentationFreeAway_of_finitePresentation_of_free _)

/-! #### Extensions -/

/-- In a short exact sequence the condition `Algebra.IsFinitePresentationFreeAway` for the outer
modules implies it for the middle one. -/
private theorem isFinitePresentationFreeAway_of_shortExact {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂]
    [Module S M₂] [AddCommGroup M₃] [Module S M₃] (i : M₁ →ₗ[S] M₂) (q : M₂ →ₗ[S] M₃)
    (hi : Function.Injective i) (hq : Function.Surjective q) (hiq : Function.Exact i q) {f : R}
    (h₁ : Algebra.IsFinitePresentationFreeAway R S M₁ f)
    (h₃ : Algebra.IsFinitePresentationFreeAway R S M₃ f) :
    Algebra.IsFinitePresentationFreeAway R S M₂ f := by
  -- the unnamed components are the finite presentation and freeness of `M₁,f` and `M₃,f`, which
  -- the two extension lemmas take as instances
  obtain ⟨hSf, _, hSfree, _⟩ := h₁
  obtain ⟨-, _, -, _⟩ := h₃
  set Sf := Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers f))
  have hi' := baseChange_injective Sf hi
  have hq' := LinearMap.baseChange_surjective Sf hq
  have hiq' := baseChange_exact Sf hiq
  exact ⟨hSf, Module.FinitePresentation.of_exact_fst _ _ hiq' hi' hq', hSfree,
    free_of_shortExact (i := (i.baseChange Sf).restrictScalars (Localization.Away f))
      (q := (q.baseChange Sf).restrictScalars (Localization.Away f)) hi' hq' hiq'⟩

/-! #### The locus of `Spec R` and the locus of `Spec (R_f)` -/

/-- Under the identification `Spec (R_f) = D(f)`, the standard open of the image of `a : R` is the
part of `D(a)` lying in `D(f)`: it is the preimage of `D(a)`, and the range of
`PrimeSpectrum.comap (algebraMap R Rf)` is `D(f)`. -/
private theorem image_comap_basicOpen_algebraMap {R : Type*} [CommRing R] (f a : R)
    (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf] :
    comap (algebraMap R Rf) '' (basicOpen (algebraMap R Rf a) : Set (PrimeSpectrum Rf)) =
      (basicOpen f : Set (PrimeSpectrum R)) ∩ (basicOpen a : Set (PrimeSpectrum R)) := by
  have h : (basicOpen (algebraMap R Rf a) : Set (PrimeSpectrum Rf)) =
      comap (algebraMap R Rf) ⁻¹' (basicOpen a : Set (PrimeSpectrum R)) := by ext q; simp
  rw [h, Set.image_preimage_eq_inter_range, localization_away_comap_range Rf f, Set.inter_comm]

/-- For `g : R_f` good for `M_f` there is an `a : R` good for `M` whose standard open, intersected
with `D(f)`, is the image of `D(g)`: writing `g = b / f ^ n` makes `D(g)` the standard open of the
image of `b`, and `a = f * b` is good because the image of `b` is. -/
private theorem exists_isFinitePresentationFreeAway_image_comap_basicOpen {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] (f : R)
    (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf]
    (Sf : Type*) [CommRing Sf] [Algebra R Sf] [Algebra S Sf] [Algebra Rf Sf]
      [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
      [IsLocalization.Away (algebraMap R S f) Sf]
    (Mf : Type*) [AddCommGroup Mf] [Module S Mf] [Module Sf Mf] [IsScalarTower S Sf Mf]
    (l : M →ₗ[S] Mf) [IsLocalizedModule (Submonoid.powers (algebraMap R S f)) l] {g : Rf}
    (hg : Algebra.IsFinitePresentationFreeAway Rf Sf Mf g) :
    ∃ a : R, Algebra.IsFinitePresentationFreeAway R S M a ∧
      comap (algebraMap R Rf) '' (basicOpen g : Set (PrimeSpectrum Rf)) =
        (basicOpen f : Set (PrimeSpectrum R)) ∩ (basicOpen a : Set (PrimeSpectrum R)) := by
  obtain ⟨n, b, hnb⟩ := IsLocalization.Away.surj f g
  have hb : Algebra.IsFinitePresentationFreeAway Rf Sf Mf (algebraMap R Rf b) :=
    hg.of_dvd ⟨_, hnb.symm⟩
  have hD : basicOpen (algebraMap R Rf b) = basicOpen g := by
    rw [← hnb, basicOpen_mul,
      basicOpen_of_isUnit ((IsLocalization.Away.algebraMap_isUnit f).pow n), inf_top_eq]
  refine ⟨f * b, (isFinitePresentationFreeAway_algebraMap_iff f b Rf Sf Mf l).mp hb, ?_⟩
  rw [← hD, image_comap_basicOpen_algebraMap f b Rf, basicOpen_mul]
  simp

namespace Algebra

/-- For a short exact sequence `0 → M₁ → M₂ → M₃ → 0` one has
`U(R → S, M₁) ∩ U(R → S, M₃) ⊆ U(R → S, M₂)`, where `U(R → S, M)` is the union of the `D(f)` over
the `f` with `Algebra.IsFinitePresentationFreeAway R S M f`. -/
@[stacks 051W]
theorem iUnion_basicOpen_isFinitePresentationFreeAway_inter_subset_of_shortExact
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup M₃] [Module S M₃] (i : M₁ →ₗ[S] M₂) (q : M₂ →ₗ[S] M₃)
    (hi : Function.Injective i) (hq : Function.Surjective q) (hiq : Function.Exact i q) :
    (⋃ f ∈ {f : R | IsFinitePresentationFreeAway R S M₁ f},
          (basicOpen f : Set (PrimeSpectrum R))) ∩
        (⋃ f ∈ {f : R | IsFinitePresentationFreeAway R S M₃ f},
          (basicOpen f : Set (PrimeSpectrum R))) ⊆
      ⋃ f ∈ {f : R | IsFinitePresentationFreeAway R S M₂ f},
        (basicOpen f : Set (PrimeSpectrum R)) := by
  rintro p ⟨hp₁, hp₃⟩
  obtain ⟨f₁, hf₁, hpf₁⟩ := Set.mem_iUnion₂.mp hp₁
  obtain ⟨f₃, hf₃, hpf₃⟩ := Set.mem_iUnion₂.mp hp₃
  refine Set.mem_iUnion₂.mpr ⟨f₁ * f₃, isFinitePresentationFreeAway_of_shortExact i q hi hq hiq
    (hf₁.of_dvd (dvd_mul_right f₁ f₃)) (hf₃.of_dvd (dvd_mul_left f₃ f₁)), ?_⟩
  rw [basicOpen_mul]
  exact ⟨hpf₁, hpf₃⟩

/-- Let `U(R → S, M)` be the union of the `D(g)` over the `g` with
`Algebra.IsFinitePresentationFreeAway R S M g`. In `Spec R_f = D(f)` one has
`U(R_f → S_f, M_f) = D(f) ∩ U(R → S, M)`. -/
@[stacks 051X]
theorem image_comap_iUnion_basicOpen_isFinitePresentationFreeAway
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M] (f : R)
    (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf]
    (Sf : Type*) [CommRing Sf] [Algebra R Sf] [Algebra S Sf] [Algebra Rf Sf]
      [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]
      [IsLocalization.Away (algebraMap R S f) Sf]
    (Mf : Type*) [AddCommGroup Mf] [Module S Mf] [Module Sf Mf] [IsScalarTower S Sf Mf]
    (l : M →ₗ[S] Mf) [IsLocalizedModule.Away (algebraMap R S f) l] :
    comap (algebraMap R Rf) ''
        (⋃ g ∈ {g : Rf | Algebra.IsFinitePresentationFreeAway Rf Sf Mf g},
          (basicOpen g : Set (PrimeSpectrum Rf))) =
      (basicOpen f : Set (PrimeSpectrum R)) ∩
        ⋃ g ∈ {g : R | Algebra.IsFinitePresentationFreeAway R S M g},
          (basicOpen g : Set (PrimeSpectrum R)) := by
  rw [Set.image_iUnion₂, Set.inter_iUnion₂]
  refine subset_antisymm (Set.iUnion₂_subset fun g hg ↦ ?_) (Set.iUnion₂_subset fun a ha ↦ ?_)
  · obtain ⟨b, hb, hgb⟩ :=
      exists_isFinitePresentationFreeAway_image_comap_basicOpen f Rf Sf Mf l hg
    rw [hgb]
    exact Set.subset_biUnion_of_mem (u := fun c : R ↦
      (basicOpen f : Set (PrimeSpectrum R)) ∩ (basicOpen c : Set (PrimeSpectrum R))) hb
  · rw [← image_comap_basicOpen_algebraMap f a Rf]
    exact Set.subset_biUnion_of_mem (u := fun c : Rf ↦
      comap (algebraMap R Rf) '' (basicOpen c : Set (PrimeSpectrum Rf)))
      ((isFinitePresentationFreeAway_algebraMap_iff f a Rf Sf Mf l).mpr
        (ha.of_dvd (dvd_mul_left a f)))

end Algebra

/-! #### Density -/

end
