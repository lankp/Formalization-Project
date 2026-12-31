/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Closure/ImageValuativeDiagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Preliminaries.Tags.StacksAttribute

/-!
# Points of a scheme-theoretic image and valuation rings

Let `f : X ⟶ Y` be a quasi-compact morphism of schemes. For every point `z` of the scheme-theoretic
image of `f` there are a valuation ring `A` with fraction field `K` and a commutative square of
morphisms `Spec K ⟶ X` and `Spec A ⟶ f.image` that sends the closed point of `A` to `z`. In
particular `z` is a specialization of a point of the image of `f`.

## Main results

* `AlgebraicGeometry.exists_valuationRing_of_image_point`: the commutative square.
* `AlgebraicGeometry.exists_specializes_of_image_point`: the specialization.

## References

* [Stacks Project, Tag 02JQ](https://stacks.math.columbia.edu/tag/02JQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `φ : R →+* S` be a ring map and let `p` and `q` be primes of `R` and `S` with `φ⁻¹(q) ⊆ p`.
There are a valuation ring `A` of the residue field `κ(q)` and a map `R →+* A`, compatible with `φ`,
under which the closed point of `A` maps to `p`. -/
private theorem exists_valuationSubring_ringHom_of_comap_le
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : PrimeSpectrum R) (q : PrimeSpectrum S) (hpq : q.asIdeal.comap φ ≤ p.asIdeal) :
    ∃ (A : ValuationSubring q.asIdeal.ResidueField) (r : R →+* A),
      (algebraMap A q.asIdeal.ResidueField).comp r =
        (algebraMap S q.asIdeal.ResidueField).comp φ ∧
      PrimeSpectrum.comap r (closedPoint A) = p := by
  have hden : p.asIdeal.primeCompl ≤ Submonoid.comap φ q.asIdeal.primeCompl :=
    fun _ hs hq ↦ hs (hpq hq)
  let θ : Localization.AtPrime p.asIdeal →+* Localization.AtPrime q.asIdeal :=
    IsLocalization.map (Localization.AtPrime q.asIdeal) φ hden
  obtain ⟨A, hA, hlocal⟩ := IsLocalRing.exists_factor_valuationRing
    ((IsLocalRing.residue (Localization.AtPrime q.asIdeal)).comp θ)
  let ρ : Localization.AtPrime p.asIdeal →+* A :=
    ((IsLocalRing.residue (Localization.AtPrime q.asIdeal)).comp θ).codRestrict A.toSubring hA
  have : IsLocalHom ρ := hlocal
  refine ⟨A, ρ.comp (algebraMap R (Localization.AtPrime p.asIdeal)), RingHom.ext fun x ↦ ?_, ?_⟩
  · exact (congrArg (IsLocalRing.residue (Localization.AtPrime q.asIdeal))
      (DFunLike.congr_fun (IsLocalization.map_comp hden) x)).trans
        (IsScalarTower.algebraMap_apply S (Localization.AtPrime q.asIdeal)
          q.asIdeal.ResidueField (φ x))
  · rw [PrimeSpectrum.comap_comp]
    change PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))
      (PrimeSpectrum.comap ρ (IsLocalRing.closedPoint A)) = p
    rw [IsLocalRing.comap_closedPoint ρ]
    exact PrimeSpectrum.ext
      (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p.asIdeal) p.asIdeal)

/-- Let `φ : R ⟶ S` be a ring map and `p` a point of `Spec R` in the closure of the image of
`Spec S`. There is a valuation ring `A` with fraction field `K` and a commutative square over
`Spec φ` from `Spec K ⟶ Spec A` that sends the closed point of `Spec A` to `p`. -/
private theorem exists_valuationRing_diagram_of_mem_closure_range
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (p : PrimeSpectrum R)
    (hp : p ∈ closure (Set.range (PrimeSpectrum.comap φ.hom))) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (K : Type u) (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K)
      (g : Spec (.of K) ⟶ Spec S) (h : Spec (.of A) ⟶ Spec R),
      g ≫ Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ h ∧
      h (closedPoint A) = p := by
  have hker : RingHom.ker φ.hom ≤ p.asIdeal := by
    rw [PrimeSpectrum.closure_range_comap] at hp
    change p ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ.hom) at hp
    simpa using hp
  obtain ⟨Q, _, hQ, hQle⟩ :=
    p.asIdeal.exists_ideal_comap_le_prime (⊥ : Ideal S) (by simpa [RingHom.ker] using hker)
  obtain ⟨A, r, hr, hclosed⟩ :=
    exists_valuationSubring_ringHom_of_comap_le φ.hom p ⟨Q, hQ⟩ hQle
  refine ⟨A, inferInstance, inferInstance, inferInstance, Q.ResidueField, inferInstance,
    inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap S Q.ResidueField)),
    Spec.map (CommRingCat.ofHom r), ?_, hclosed⟩
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hr.symm)

/-- The support of the kernel of a quasi-compact morphism, pulled back to an open subscheme of the
target. -/
private lemma mem_support_ker_pullback_snd {X Y U : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (j : U ⟶ Y) [IsOpenImmersion j] [IsAffine U] {x : U}
    (hx : j x ∈ f.ker.support) : x ∈ (pullback.snd f j).ker.support := by
  apply j.isOpenEmbedding.injective.mem_set_image.mp
  have hs : ((pullback.snd f j).ker.support : Set U) =
      U.zeroLocus (↑((pullback.snd f j).ker.ideal ⟨⊤, isAffineOpen_top _⟩) : Set Γ(U, ⊤)) := by
    ext t
    exact Scheme.IdealSheafData.mem_support_iff_of_mem (by simp)
  rw [hs, Scheme.image_zeroLocus,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f (pullback.snd f j)
      (pullback.fst f j) j (IsPullback.of_hasPullback f j).flip,
    Ideal.coe_comap,
    Set.image_preimage_eq _ (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).inv).2]
  exact ⟨((Scheme.IdealSheafData.coe_support_inter _ _).le ⟨hx, by simp⟩).1, ⟨_, rfl⟩⟩

/-- Every point of the support of the ideal sheaf `f.ker` of a quasi-compact morphism `f` is
reached by a valuation ring, in the sense that it is the image of the closed point of a morphism
`Spec A ⟶ Y` which, over the fraction field of `A`, factors through `X`. -/
public theorem exists_valuationRing_diagram_of_mem_support_ker
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (y : Y)
    (hy : y ∈ f.ker.support) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (K : Type u) (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K)
      (g : Spec (.of K) ⟶ X) (h : Spec (.of A) ⟶ Y),
      g ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ h ∧
      h (closedPoint A) = y := by
  wlog hY : ∃ R, Y = Spec R generalizing X Y
  · let 𝒰 := Y.affineCover
    obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq y
    let hstable : MorphismProperty.IsStableUnderBaseChangeAlong
        (@QuasiCompact) (𝒰.f i) :=
      ⟨fun pb hqc ↦ quasiCompact_isStableUnderBaseChange.of_isPullback pb hqc⟩
    let hqc : QuasiCompact (pullback.snd f (𝒰.f i)) :=
      MorphismProperty.pullback_snd f (𝒰.f i) inferInstance
    have hx := mem_support_ker_pullback_snd f (𝒰.f i) hy
    obtain ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g', h', hcomm, hclosed⟩ :=
      this (pullback.snd f (𝒰.f i)) x hx ⟨_, rfl⟩
    refine ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g' ≫ pullback.fst f (𝒰.f i), h' ≫ 𝒰.f i, ?_,
      congrArg (𝒰.f i) hclosed⟩
    rw [Category.assoc, pullback.condition, reassoc_of% hcomm]
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S generalizing X R
  · let compactX : CompactSpace X :=
      (quasiCompact_iff_compactSpace (f := f)).mp ‹QuasiCompact f›
    let 𝒱 := X.affineCover.finiteSubcover
    obtain ⟨_, ⟨i, rfl⟩, hy'⟩ := (f.iUnion_support_ker_openCover_map_comp 𝒱).ge hy
    let hqc : QuasiCompact (𝒱.f i ≫ f) :=
      (quasiCompact_iff_compactSpace (f := 𝒱.f i ≫ f)).mpr inferInstance
    obtain ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g', h', hcomm, hclosed⟩ :=
      this R (𝒱.f i ≫ f) y hy' ⟨_, rfl⟩
    exact ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g' ≫ 𝒱.f i, h', by simpa using hcomm, hclosed⟩
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  exact exists_valuationRing_diagram_of_mem_closure_range φ y
    ((Scheme.Hom.support_ker (Spec.map φ)).symm ▸ hy)

/-- Every point of the scheme-theoretic image of a quasi-compact morphism is reached
by a map from a valuation ring whose generic point factors through the source. -/
@[stacks 02JQ "valuative diagram"]
public theorem exists_valuationRing_of_image_point
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (z : f.image) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (K : Type u) (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K)
      (g : Spec (.of K) ⟶ X) (h : Spec (.of A) ⟶ f.image),
      g ≫ f.toImage =
        Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ h ∧
      h (closedPoint A) = z := by
  have hz : z ∈ f.toImage.ker.support := by
    have hs : (f.toImage.ker.support : Set f.image) = Set.univ := by
      rw [Scheme.Hom.support_ker]
      exact f.toImage.denseRange.closure_range
    change (z : f.image) ∈ (f.toImage.ker.support : Set f.image)
    rw [hs]
    exact Set.mem_univ z
  exact exists_valuationRing_diagram_of_mem_support_ker f.toImage z hz

/-- A point of the scheme-theoretic image is a specialization of a point coming
from the source. -/
@[stacks 02JQ "specialization consequence"]
public theorem exists_specializes_of_image_point
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (z : f.image) :
    ∃ x : X, f x ⤳ f.imageι z := by
  obtain ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g, h, hcomm, hclosed⟩ :=
    exists_valuationRing_of_image_point f z
  refine ⟨g (genericPoint (Spec (.of K))), ?_⟩
  have hgen :
      Spec.map (CommRingCat.ofHom (algebraMap A K)) (genericPoint (Spec (.of K))) =
        genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext
      ((RingHom.injective_iff_ker_eq_bot (algebraMap A K)).mp (IsFractionRing.injective A K))
  have heq : f (g (genericPoint (Spec (.of K)))) =
      f.imageι (h (genericPoint (Spec (.of A)))) := by
    have hf := congrArg (fun k : X ⟶ Y => k (g (genericPoint (Spec (.of K)))))
      (Scheme.Hom.toImage_imageι (f := f))
    simp only [Scheme.Hom.comp_apply] at hf
    rw [← hf]
    have hc := congrArg (fun k : Spec (.of K) ⟶ f.image =>
      k (genericPoint (Spec (.of K)))) hcomm
    simpa only [Scheme.Hom.comp_apply, hgen] using congrArg f.imageι hc
  rw [heq, ← hclosed]
  exact ((genericPoint_specializes (closedPoint A)).map h.base.hom.continuous).map
    f.imageι.base.hom.continuous

end AlgebraicGeometry

end
