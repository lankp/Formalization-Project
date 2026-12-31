/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/FiniteFreeDominationAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Etale.FiniteFlatCover
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# Finite locally free morphisms over an étale morphism of affine schemes

## Main results

* `DCAG.Topologies.Etale.exists_isFiniteLocallyFree_surjective_finite_openCover_lift`: for a
  surjective étale morphism `U ⟶ S` of affine schemes there is a surjective finite locally free
  morphism `T ⟶ S` that lifts to `U` on the members of a finite open covering of `T`.

## References

* [Stacks Project, Tag 02LH](https://stacks.math.columbia.edu/tag/02LH)
* [Stacks Project, Tag 00UG](https://stacks.math.columbia.edu/tag/00UG)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Topologies.Etale

/-- Let `R → A` be étale and faithfully flat.  Then there are a finite, finitely presented and
faithfully flat `R`-algebra `S'` and finitely many basic opens `D(c i)` that cover `Spec S'`, with
maps `A → S'_{c i}` over `R`.  See also [Stacks, Tag 00UG]. -/
theorem exists_finite_faithfullyFlat_finite_away_cover (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A] [Module.FaithfullyFlat R A] :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra R S'),
      Module.Finite R S' ∧ Algebra.FinitePresentation R S' ∧ Module.FaithfullyFlat R S' ∧
        ∃ (ι : Type u) (_ : Finite ι) (c : ι → S'),
          (⋃ i, (PrimeSpectrum.basicOpen (c i) : Set (PrimeSpectrum S'))) = Set.univ ∧
            ∃ ψ : ∀ i, A →+* Localization.Away (c i), ∀ i,
              (ψ i).comp (algebraMap R A) =
                (algebraMap S' (Localization.Away (c i))).comp (algebraMap R S') := by
  classical
  obtain ⟨S', _, _, hfin, hfp, hff, hS'⟩ :=
    Algebra.Etale.exists_finite_faithfullyFlat_forall_exists_comp_eq.{u, u, u} R A
  choose c hc hcB using fun q : PrimeSpectrum S' ↦ hS' q.asIdeal q.isPrime
  choose ψ hψ using fun q : PrimeSpectrum S' ↦
    hcB q (Localization.Away (c q)) inferInstance inferInstance inferInstance
  have hopen : ∀ q : PrimeSpectrum S',
      IsOpen (PrimeSpectrum.basicOpen (c q) : Set (PrimeSpectrum S')) :=
    fun q ↦ (PrimeSpectrum.basicOpen (c q)).2
  have hsub : (Set.univ : Set (PrimeSpectrum S')) ⊆
      ⋃ q, (PrimeSpectrum.basicOpen (c q) : Set (PrimeSpectrum S')) := fun q _ ↦
    Set.mem_iUnion.2 ⟨q, hc q⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover _ hopen hsub
  refine ⟨S', inferInstance, inferInstance, hfin, hfp, hff, {q : PrimeSpectrum S' // q ∈ J},
    inferInstance, fun q ↦ c q.1, Set.eq_univ_of_univ_subset ?_, fun q ↦ ψ q.1, fun q ↦ hψ q.1⟩
  refine hJ.trans (le_of_eq ?_)
  exact (Set.iUnion_subtype (fun q : PrimeSpectrum S' ↦ q ∈ J)
    fun q ↦ (PrimeSpectrum.basicOpen (c q.1) : Set (PrimeSpectrum S'))).symm

/-- A morphism of affine schemes corresponds to `Spec` of its map of global sections. -/
theorem isoSpec_inv_comp {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    X.isoSpec.inv ≫ f = Spec.map f.appTop ≫ Y.isoSpec.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa only [Scheme.isoSpec_hom] using Scheme.toSpecΓ_naturality f

/-- The global sections of a surjective étale morphism of affine schemes form an étale and
faithfully flat algebra. -/
private theorem etale_and_faithfullyFlat_appTop {U S : Scheme.{u}} [IsAffine U] [IsAffine S]
    (f : U ⟶ S) [Etale f] [Surjective f] :
    letI := f.appTop.hom.toAlgebra
    Algebra.Etale Γ(S, ⊤) Γ(U, ⊤) ∧ Module.FaithfullyFlat Γ(S, ⊤) Γ(U, ⊤) := by
  let : Algebra Γ(S, ⊤) Γ(U, ⊤) := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(S, ⊤) Γ(U, ⊤) := HasRingHomProperty.iff_of_isAffine.mp ‹Etale f›
  have hspec : Spec.map f.appTop = U.isoSpec.inv ≫ f ≫ S.isoSpec.hom := by
    rw [← Category.assoc, isoSpec_inv_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsurj : Surjective (Spec.map f.appTop) := by
    rw [hspec]
    infer_instance
  exact ⟨this, Module.FaithfullyFlat.of_comap_surjective ((surjective_iff _).mp hsurj)⟩

/-- Let `R'` be a finite, finitely presented and faithfully flat `R`-algebra and `S ≅ Spec R`.  Then
`Spec R' ⟶ S` is finite locally free and surjective. -/
private theorem isFiniteLocallyFree_and_surjective_specMap_comp {R R' : Type u} [CommRing R]
    [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Algebra.FinitePresentation R R']
    [Module.FaithfullyFlat R R'] {S : Scheme.{u}} (e : Spec (.of R) ⟶ S) [IsIso e] :
    DCAG.Morphisms.IsFiniteLocallyFree (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ e) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ e) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (surjective_iff _).mpr PrimeSpectrum.comap_surjective_of_faithfullyFlat
  rw [DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

/-- The open covering of `Spec R` by the `Spec R_{c i}`, for basic opens `D(c i)` that cover it. -/
private noncomputable def awayOpenCover {R ι : Type u} [CommRing R] (c : ι → R)
    (hc : (⋃ i, (PrimeSpectrum.basicOpen (c i) : Set (PrimeSpectrum R))) = Set.univ) :
    (Spec (CommRingCat.of R)).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (CommRingCat.of (Localization.Away (c i))))
    (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (c i))))) fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc.ge (Set.mem_univ (x : PrimeSpectrum R)))
      exact ⟨i, (PrimeSpectrum.localization_away_comap_range (Localization.Away (c i)) (c i)).ge hi⟩

/-- Let `U ⟶ S` be a surjective étale morphism of affine schemes.  Then there are a surjective
finite locally free morphism `T ⟶ S` and a finite open covering of `T` whose members map to `U` over
`S`. -/
@[stacks 02LH]
theorem exists_isFiniteLocallyFree_surjective_finite_openCover_lift
    {U S : Scheme.{u}} [IsAffine U] [IsAffine S] (f : U ⟶ S) [Etale f] [Surjective f] :
    ∃ (T : Scheme.{u}) (p : T ⟶ S),
      DCAG.Morphisms.IsFiniteLocallyFree p ∧ Surjective p ∧
        ∃ 𝒯 : T.OpenCover.{u}, Finite 𝒯.I₀ ∧
          ∃ g : ∀ i, 𝒯.X i ⟶ U, ∀ i, 𝒯.f i ≫ p = g i ≫ f := by
  let : Algebra Γ(S, ⊤) Γ(U, ⊤) := f.appTop.hom.toAlgebra
  obtain ⟨_, _⟩ := etale_and_faithfullyFlat_appTop f
  obtain ⟨S', _, _, _, _, _, ι, hι, c, hcov, ψ, hψ⟩ :=
    exists_finite_faithfullyFlat_finite_away_cover Γ(S, ⊤) Γ(U, ⊤)
  obtain ⟨hfree, hsurj⟩ :=
    isFiniteLocallyFree_and_surjective_specMap_comp (R' := S') S.isoSpec.inv
  refine ⟨Spec (CommRingCat.of S'), _, hfree, hsurj, awayOpenCover c hcov, hι,
    fun i ↦ Spec.map (CommRingCat.ofHom (ψ i)) ≫ U.isoSpec.inv, fun i ↦ ?_⟩
  change Spec.map (CommRingCat.ofHom (algebraMap S' (Localization.Away (c i)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) S')) ≫ S.isoSpec.inv =
    (Spec.map (CommRingCat.ofHom (ψ i)) ≫ U.isoSpec.inv) ≫ f
  rw [Category.assoc, isoSpec_inv_comp, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  exact (CommRingCat.hom_ext (hψ i)).symm

end DCAG.Topologies.Etale
