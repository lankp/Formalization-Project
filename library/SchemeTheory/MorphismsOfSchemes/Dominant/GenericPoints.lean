/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-compact dominant morphisms and generic points

## Main results

* `AlgebraicGeometry.exists_open_nhds_disjoint_range_of_quasiCompact`: a generic point outside the
  image of a quasi-compact morphism has an open neighbourhood with empty preimage.
* `AlgebraicGeometry.isDominant_iff_genericPoints_subset_range`: a quasi-compact morphism is
  dominant if and only if its image contains the generic points of the target.

## References

* [Stacks Project, Tag 01RL](https://stacks.math.columbia.edu/tag/01RL)
* [Stacks Project, Tag 02NE](https://stacks.math.columbia.edu/tag/02NE)
-/

@[expose] public section

open CategoryTheory Set TopologicalSpace

universe u

namespace AlgebraicGeometry

section QuasiCompact

/-- A minimal prime in the closure of the image of `Spec B ⟶ Spec A` lies in the image. -/
private theorem minPoint_range {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (p : PrimeSpectrum A)
    (hp : p.asIdeal ∈ minimalPrimes A)
    (hcl : p ∈ closure (Set.range (PrimeSpectrum.comap φ))) :
    p ∈ Set.range (PrimeSpectrum.comap φ) := by
  rw [PrimeSpectrum.closure_range_comap] at hcl
  have hmin : p.asIdeal ∈ (RingHom.ker φ).minimalPrimes := by
    simp only [Set.mem_ofPred, Ideal.IsMinimalPrime] at hp ⊢
    exact ⟨⟨hp.1.1, (PrimeSpectrum.mem_zeroLocus p _).mp hcl⟩,
      fun q hq hqle ↦ hp.2 ⟨hq.1, bot_le⟩ hqle⟩
  obtain ⟨q, hq, _, hqeq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes φ p.asIdeal hmin
  exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqeq⟩

/-- An irreducible component contained in the closure of a point is the closure. -/
private theorem closure_singleton_eq_of_subset {S : Type*} [TopologicalSpace S]
    {T : Set S} (hT : T ∈ irreducibleComponents S) {y : S} (h : T ⊆ closure ({y} : Set S)) :
    closure ({y} : Set S) = T :=
  (hT.2 isIrreducible_singleton.closure h).antisymm h

/-- If a generic point lies in the closure of `y`, then it is `y`. -/
private theorem eq_of_genericPoint_mem_closure_singleton {S : Type*} [TopologicalSpace S]
    [T0Space S] {η y : S} (hη : η ∈ genericPoints S)
    (hy : η ∈ closure ({y} : Set S)) : y = η := by
  have hC : closure ({η} : Set S) ∈ irreducibleComponents S := hη
  have hsub : closure ({η} : Set S) ⊆ closure ({y} : Set S) :=
    closure_minimal (by simpa using hy) isClosed_closure
  have hsub' : closure ({y} : Set S) ⊆ closure ({η} : Set S) :=
    (closure_singleton_eq_of_subset hC hsub).le
  exact (inseparable_iff_specializes_and.2 ⟨specializes_iff_mem_closure.mpr hy,
    specializes_iff_mem_closure.mpr (hsub' (subset_closure (Set.mem_singleton y)))⟩).eq

/-- A generic point has no proper generalization. -/
private theorem stableUnderGeneralization_singleton_of_mem_genericPoints {S : Type*}
    [TopologicalSpace S] [T0Space S] {η : S} (hη : η ∈ genericPoints S) :
    StableUnderGeneralization ({η} : Set S) := by
  intro x y hy hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact Set.mem_singleton_iff.mpr
    (eq_of_genericPoint_mem_closure_singleton hη (specializes_iff_mem_closure.mp hy))

/-- A minimal prime in the closure of the image of `Spec B ⟶ Spec A` lies in the image. -/
private theorem specMap_minPoint_range {A B : CommRingCat} (φ : A ⟶ B)
    (p : Spec A) (hp : p.asIdeal ∈ minimalPrimes A)
    (hcl : p ∈ closure (Set.range (Spec.map φ))) :
    p ∈ Set.range (Spec.map φ) := by
  change (p : PrimeSpectrum A) ∈
    closure (Set.range (PrimeSpectrum.comap φ.hom)) at hcl
  exact minPoint_range φ.hom p hp hcl

/-- A generic point in an affine open `U` is a minimal prime of `Γ(S, U)`. -/
private theorem isoSpec_mem_minimalPrimes_of_mem_genericPoints {S : Scheme} {U : S.Opens}
    (hU : IsAffineOpen U) {η : S} (hη : η ∈ genericPoints S) (hηU : η ∈ U) :
    (hU.isoSpec.hom ⟨η, hηU⟩).asIdeal ∈ minimalPrimes Γ(S, U) := by
  let ηU : (↑U : Scheme) := ⟨η, hηU⟩
  let p : Spec Γ(S, U) := hU.isoSpec.hom ηU
  have hpStable : StableUnderGeneralization ({p} : Set (PrimeSpectrum Γ(S, U))) := by
    intro x y hy hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    have hyU : hU.isoSpec.inv y ⤳ ηU := by
      simpa [p] using hy.map (Scheme.Hom.continuous hU.isoSpec.inv)
    have hyS : U.ι (hU.isoSpec.inv y) ⤳ η := hyU.map (Scheme.Hom.continuous U.ι)
    have hyEtaU : hU.isoSpec.inv y = ηU :=
      Subtype.ext (stableUnderGeneralization_singleton_of_mem_genericPoints hη hyS rfl)
    refine hU.isoSpec.schemeIsoToHomeo.symm.injective ?_
    change hU.isoSpec.inv y = hU.isoSpec.inv p
    simpa [p] using hyEtaU
  exact PrimeSpectrum.stableUnderGeneralization_singleton.mp hpStable

/-- Let `U` be an affine open and `l : Spec R ⟶ U` a morphism. A minimal prime of `Γ(S, U)` in the
closure of the image of `l` lies in the image. -/
private theorem mem_range_of_mem_closure_of_isAffineOpen {S : Scheme} {U : S.Opens}
    (hU : IsAffineOpen U) {R : CommRingCat} (l : Spec R ⟶ (↑U : Scheme)) (y : (↑U : Scheme))
    (hy : (hU.isoSpec.hom y).asIdeal ∈ minimalPrimes Γ(S, U))
    (hcl : y ∈ closure (Set.range l)) : y ∈ Set.range l := by
  let p : Spec Γ(S, U) := hU.isoSpec.hom y
  let hAffine : Spec R ⟶ Spec Γ(S, U) := l ≫ hU.isoSpec.hom
  have hAffineRange : Set.range hAffine = hU.isoSpec.hom '' Set.range l :=
    Set.range_comp hU.isoSpec.hom l
  have hpCl : p ∈ closure (Set.range hAffine) := by
    rw [hAffineRange]
    exact (image_closure_subset_closure_image
      (f := hU.isoSpec.hom) hU.isoSpec.hom.continuous) ⟨y, hcl, rfl⟩
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective hAffine
  obtain ⟨x, hx⟩ := specMap_minPoint_range ψ p hy (by rwa [hψ])
  have hxAffine : hAffine x = p := by rwa [← hψ]
  have hx' : hU.isoSpec.hom (l x) = hU.isoSpec.hom y := by
    simpa [hAffine, p] using hxAffine
  refine ⟨x, hU.isoSpec.schemeIsoToHomeo.injective ?_⟩
  change Scheme.homeoOfIso hU.isoSpec (l x) = Scheme.homeoOfIso hU.isoSpec y
  rwa [Scheme.homeoOfIso_apply]

/-- Let `l` be a morphism to an open `U` of `S`. A point of `U` in the closure in `S` of the image
of `l` lies in the closure in `U` of the image. -/
private theorem mem_closure_range_of_comp_ι {T S : Scheme} {U : S.Opens} (l : T ⟶ U.toScheme)
    {η : S} (hηU : η ∈ U) (hη : η ∈ closure (Set.range (l ≫ U.ι))) :
    (⟨η, hηU⟩ : U.toScheme) ∈ closure (Set.range l) := by
  rw [U.ι.isOpenEmbedding.toIsEmbedding.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact hη

/-- A generic point in the closure of the image of a quasi-compact morphism lies in the image. -/
private theorem qc_genericPoint_mem_range_of_mem_closure
    {X S : Scheme} (f : X ⟶ S) [QuasiCompact f]
    (η : S) (hη : η ∈ genericPoints S)
    (hηcl : η ∈ closure (Set.range f)) :
    η ∈ Set.range f := by
  let i := S.affineCover.idx η
  let U : S.Opens := (S.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (S.affineCover.f i)
  have hηU : η ∈ U := by
    simpa [U] using S.affineCover.covers η
  obtain ⟨R, g, hg⟩ :=
    (isCompact_iff_exists (U := f ⁻¹ᵁ U)).mp (f.isCompact_preimage hU.isCompact)
  let h : Spec R ⟶ S := g ≫ f
  have hrange : Set.range h = Set.range f ∩ (U : Set S) := by
    change Set.range (f ∘ g) = _
    rw [Set.range_comp, hg]
    change f '' (f ⁻¹' (U : Set S)) = _
    simpa only [Set.inter_comm] using (Set.image_preimage_eq_inter_range (f := f) (t := U))
  have hηhcl : η ∈ closure (Set.range h) := by
    rw [hrange]
    exact U.isOpen.closure_inter ⟨hηcl, hηU⟩
  have hsub : Set.range h ⊆ Set.range U.ι := by
    rw [hrange]
    exact fun z hz ↦ ⟨⟨z, hz.2⟩, rfl⟩
  let l : Spec R ⟶ (↑U : Scheme) := IsOpenImmersion.lift U.ι h hsub
  have hlift : l ≫ U.ι = h := IsOpenImmersion.lift_fac U.ι h hsub
  obtain ⟨x, hx⟩ := mem_range_of_mem_closure_of_isAffineOpen hU l ⟨η, hηU⟩
    (isoSpec_mem_minimalPrimes_of_mem_genericPoints hU hη hηU)
    (mem_closure_range_of_comp_ι l hηU (hlift ▸ hηhcl))
  exact ⟨g x, (congr($hlift x)).symm.trans (congrArg U.ι hx)⟩

/-- A generic point outside the image of a quasi-compact morphism has an open neighbourhood with
empty preimage ([Stacks, Tag 02NE]). -/
@[stacks 02NE, ega "IV 9.7.5.1" "more general"]
theorem exists_open_nhds_disjoint_range_of_quasiCompact
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    (η : S) (hη : η ∈ genericPoints S) (hηf : η ∉ Set.range f) :
    ∃ V : S.Opens, η ∈ V ∧ f ⁻¹ᵁ V = ⊥ := by
  let V : S.Opens := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨V, fun hηcl ↦ hηf (qc_genericPoint_mem_range_of_mem_closure f η hη hηcl), ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hxV : f x ∉ closure (Set.range f) := by
    simpa [Scheme.Hom.mem_preimage, V, Set.mem_compl_iff] using hx
  exact (hxV (subset_closure ⟨x, rfl⟩)).elim

/-- A quasi-compact morphism is dominant if and only if its image contains the generic points of the
target ([Stacks, Tag 01RL]). -/
@[stacks 01RL, ega "IV 1.1.5" "a) <=> b)", ega "I 6.6.5"]
theorem isDominant_iff_genericPoints_subset_range {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] :
    IsDominant f ↔ genericPoints S ⊆ Set.range f := by
  rw [isDominant_iff, DenseRange]
  constructor
  · intro hf η hη
    by_contra hηf
    obtain ⟨V, hV, hVpre⟩ := exists_open_nhds_disjoint_range_of_quasiCompact f η hη hηf
    obtain ⟨_, hx, y, rfl⟩ := hf.inter_open_nonempty V V.2 ⟨η, hV⟩
    simpa [hVpre] using (show y ∈ f ⁻¹ᵁ V from hx)
  · exact fun hf ↦ (dense_iff_closure_eq.mpr genericPoints.closure).mono hf

end QuasiCompact

end AlgebraicGeometry
