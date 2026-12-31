/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; statements of the steps, names,
names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.LocalDecomposition
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseIdempotents

/-!
# Finite morphisms have property (B)

## Main results

* `DCAG.EtaleCohomology.hasPropertyB_of_isFinite`: finite morphisms have property (B).

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped TensorProduct

universe u

namespace DCAG.EtaleCohomology

/-- A ring isomorphism is an isomorphism in `CommRingCat`. -/
theorem isIso_ofHom_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (ε : R ≃+* S) :
    IsIso (CommRingCat.ofHom ε.toRingHom) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr ε.bijective

/-- The spectrum of a finite product of rings is the disjoint union of the spectra. -/
noncomputable def sigmaSpecIsoOfAlgEquiv {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {L : Type u} [Finite L] (F : L → Type u) [∀ l, CommRing (F l)] [∀ l, Algebra A (F l)]
    (ε : R ≃ₐ[A] (∀ l, F l)) :
    (∐ fun l ↦ Spec (CommRingCat.of (F l))) ≅ Spec (CommRingCat.of R) :=
  have : IsIso (CommRingCat.ofHom ε.toRingEquiv.toRingHom) :=
    isIso_ofHom_ringEquiv ε.toRingEquiv
  (asIso (sigmaSpec fun l ↦ CommRingCat.of (F l))).trans
    (asIso (Spec.map (CommRingCat.ofHom ε.toRingEquiv.toRingHom)))

/-- `sigmaSpecIsoOfAlgEquiv` on a component is the spectrum of the projection. -/
theorem sigmaSpecIsoOfAlgEquiv_ι {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {L : Type u} [Finite L] (F : L → Type u) [∀ l, CommRing (F l)] [∀ l, Algebra A (F l)]
    (ε : R ≃ₐ[A] (∀ l, F l)) (l : L) :
    Sigma.ι _ l ≫ (sigmaSpecIsoOfAlgEquiv F ε).hom =
      Spec.map (CommRingCat.ofHom ((Pi.evalRingHom (fun l ↦ F l) l).comp
        ε.toRingEquiv.toRingHom)) := by
  have h : (sigmaSpecIsoOfAlgEquiv F ε).hom =
      sigmaSpec (fun l ↦ CommRingCat.of (F l)) ≫
        Spec.map (CommRingCat.ofHom ε.toRingEquiv.toRingHom) := rfl
  rw [h, ← Category.assoc, ι_sigmaSpec]
  exact (Spec.map_comp _ _).symm

/-- The morphism of spectra of an algebra is étale if and only if the algebra is. -/
private theorem etale_spec_map_algebraMap_iff {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) ↔ Algebra.Etale R S :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).trans RingHom.etale_algebraMap

/-- Every étale covering of `Spec B` has a refinement by the spectra of finitely many étale
`B`-algebras. -/
theorem exists_finite_etale_refinement {B : Type u} [CommRing B]
    (U : (Spec (CommRingCat.of B)).Cover.{u} Scheme.etalePrecoverage) :
    ∃ (K : Type u) (_ : Finite K) (C : K → Type u) (_ : ∀ k, CommRing (C k))
      (_ : ∀ k, Algebra B (C k)) (_ : ∀ k, Algebra.Etale B (C k))
      (idx : K → U.I₀) (ρ : ∀ k, Spec (CommRingCat.of (C k)) ⟶ U.X (idx k)),
      (∀ k, ρ k ≫ U.f (idx k) = Spec.map (CommRingCat.ofHom (algebraMap B (C k)))) ∧
      ∀ q : PrimeSpectrum B, ∃ k, q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (C k))) := by
  obtain ⟨𝒲, hfin, r, -⟩ := exists_finite_affine_etale_refinement U
  let : ∀ k, Algebra B ↥(𝒲.X k) := fun k ↦ (Spec.preimage (𝒲.f k)).hom.toAlgebra
  have hmap (k) : Spec.map (CommRingCat.ofHom (algebraMap B ↥(𝒲.X k))) = 𝒲.f k :=
    Spec.map_preimage (𝒲.f k)
  refine ⟨𝒲.I₀, hfin, fun k ↦ ↥(𝒲.X k), fun k ↦ inferInstance, fun k ↦ inferInstance,
    fun k ↦ etale_spec_map_algebraMap_iff.1 ?_, r.s₀, r.h₀, fun k ↦ (r.w₀ k).trans (hmap k).symm,
    fun q ↦ ?_⟩
  · rw [hmap k]
    exact 𝒲.map_prop k
  · obtain ⟨x, hx⟩ := 𝒲.covers q
    exact ⟨𝒲.idx q, x, (congrArg (fun h : Spec (𝒲.X (𝒲.idx q)) ⟶ _ ↦ h x) (hmap _)).trans hx⟩

/-- `HasEtaleLocalDecompositionAt` for the spectrum of a finite algebra. -/
theorem hasEtaleLocalDecompositionAt_spec {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (U : (Spec (CommRingCat.of B)).Cover.{u} Scheme.etalePrecoverage)
    (p : PrimeSpectrum A) :
    HasEtaleLocalDecompositionAt (Spec.map (CommRingCat.ofHom (algebraMap A B))) U p := by
  obtain ⟨K, _, C, _, _, _, idx, ρ, hρ, hcov⟩ := exists_finite_etale_refinement U
  obtain ⟨A₁, _, _, _, p₁, _, hp₁, L, _, κ, F, _, _, _, _, ⟨ε⟩⟩ :=
    exists_etale_tensor_algEquiv_pi C hcov p.asIdeal
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A A₁))) :=
    etale_spec_map_algebraMap_iff.2 inferInstance
  refine ⟨⟨Spec (.of A₁), ⟨p₁, ‹_›⟩, Spec.map (CommRingCat.ofHom (algebraMap A A₁)),
      PrimeSpectrum.ext hp₁.over.symm⟩, L, fun l ↦ Spec (.of (F l)), fun l ↦ idx (κ l),
    (sigmaSpecIsoOfAlgEquiv F ε).trans (pullbackSpecIso A B A₁).symm,
    fun l ↦ Spec.map (CommRingCat.ofHom (algebraMap (C (κ l)) (F l))) ≫ ρ (κ l), fun l ↦ ?_⟩
  rw [Category.assoc, hρ, Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackSpecIso_inv_fst,
    ← Category.assoc, sigmaSpecIsoOfAlgEquiv_ι, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  congr 2
  ext b
  exact (congrFun (ε.commutes b) l).symm

/-- `HasEtaleLocalDecompositionAt` for a finite morphism. -/
theorem hasEtaleLocalDecompositionAt_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (U : X.Cover.{u} Scheme.etalePrecoverage) (s : S) : HasEtaleLocalDecompositionAt f U s := by
  obtain ⟨N, hN⟩ := exists_affine_etale_neighborhood s
  let f' := pullback.snd f N.toBase
  have : IsAffine (pullback f N.toBase) := isAffine_of_isAffineHom f'
  let := f'.appTop.hom.toAlgebra
  have : Module.Finite Γ(N.scheme, ⊤) Γ(pullback f N.toBase, ⊤) :=
    IsFinite.finite_app f' ⊤ (isAffineOpen_top N.scheme)
  have H : IsPullback (pullback f N.toBase).isoSpec.inv (Spec.map f'.appTop) f'
      N.scheme.isoSpec.inv :=
    .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f').symm⟩
  refine .of_isPullback (H.paste_horiz (.of_hasPullback f N.toBase)) U
    (s' := N.scheme.isoSpec.hom N.point) ?_ (hasEtaleLocalDecompositionAt_spec _ _)
  rw [Scheme.Hom.comp_apply, Scheme.hom_inv_apply, N.map_point]

/-- Finite morphisms have property (B). -/
@[stacks 04DQ]
theorem hasPropertyB_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] : HasPropertyB f :=
  hasPropertyB_of_hasEtaleLocalDecompositionAt f fun _ _ U v ↦
    hasEtaleLocalDecompositionAt_of_isFinite _ U v

end DCAG.EtaleCohomology
