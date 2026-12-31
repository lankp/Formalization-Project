/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/SyntomicDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.MoreOnAlgebra.Locality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
import SchemeTheory.MoreOnMorphisms.PseudoCoherentMap.Quotient

/-!
# Descent of pseudo-coherence along a faithfully flat syntomic homomorphism

Let `R → A → A'` be homomorphisms of rings with `A → A'` syntomic and faithfully flat. If `A'` is
pseudo-coherent over `R`, so is `A`.

Let `A = P ⧸ I` for a polynomial ring `P` over `R`. Locally on `A'` there is a flat `P`-algebra `T`
of finite presentation with `T ⧸ I T = A'`. The image of `Spec T` in `Spec P` is open, and over a
principal open subset `D(f)` in it the pseudo-coherence of `I` descends from `T_f` to `P_f`.

## Main definitions

* `DCAG.PseudoCoherence.extendScalarsIdealIso`: `T ⊗ I ≅ I T` for a flat `P`-algebra `T`.
* `DCAG.PseudoCoherent.quotientMapAwayAlgEquiv`: `P_f ⧸ I P_f` is the localization of `P ⧸ I` at
  `f`.

## Main results

* `DCAG.PseudoCoherence.isModulePseudoCoherent_of_extendScalars_of_faithfullyFlat`: descent of
  pseudo-coherence of modules along a faithfully flat homomorphism.
* `Algebra.PseudoCoherent.of_syntomic_faithfullyFlat`: the result above.

## References

* [Stacks Project, Tag 0698](https://stacks.math.columbia.edu/tag/0698)
* [Stacks Project, Tag 0697](https://stacks.math.columbia.edu/tag/0697)
* [Stacks Project, Tag 068R](https://stacks.math.columbia.edu/tag/068R)
* [Stacks Project, Tag 066C](https://stacks.math.columbia.edu/tag/066C)
* [Stacks Project, Tag 00T0](https://stacks.math.columbia.edu/tag/00T0)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.PseudoCoherence

/-- For a flat homomorphism `P → T` and an ideal `I` of `P`, the module `T ⊗ I` is the ideal `I T`.
-/
def extendScalarsIdealIso {P T : Type u} [CommRing P] [CommRing T] (f : P →+* T)
    (hf : f.Flat) (I : Ideal P) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of P I) ≅ ModuleCat.of T (I.map f) := by
  letI : Algebra P T := f.toAlgebra
  have hflat : Module.Flat P T := hf
  let l : I →ₗ[P] T := (Algebra.linearMap P T) ∘ₗ I.subtype
  let φ : TensorProduct P T I →ₗ[T] T := LinearMap.liftBaseChange T l
  have hfun : (φ : TensorProduct P T I → T) =
      (TensorProduct.rid P T) ∘ (LinearMap.lTensor T I.subtype) := by
    funext z
    induction z with
    | tmul t x => simp [φ, l, Algebra.smul_def, mul_comm]
    | add a b ha hb =>
      simp only [map_add, Function.comp_apply] at *
      rw [ha, hb]
  have hinj : Function.Injective φ := by
    rw [hfun]
    exact (TensorProduct.rid P T).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have hrange : LinearMap.range φ = I.map f := by
    rw [show φ = LinearMap.liftBaseChange T l from rfl, LinearMap.range_liftBaseChange]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro y ⟨x, rfl⟩
      exact Ideal.mem_map_of_mem _ x.2
    · rw [Ideal.map, Ideal.span_le]
      rintro y ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofInjective φ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange).toModuleIso

/-- A module over `P` is pseudo-coherent if its extension of scalars along a faithfully flat
homomorphism `P → T` is. See also [SGA, 6 III 1.10]. -/
theorem isModulePseudoCoherent_of_extendScalars_of_faithfullyFlat
    {P T : Type u} [CommRing P] [CommRing T] (f : P →+* T) (hf : f.FaithfullyFlat)
    (M : ModuleCat.{u} P)
    (h : IsModulePseudoCoherent (R := T) ((ModuleCat.extendScalars.{u, u, u} f).obj M)) :
    IsModulePseudoCoherent (R := P) M := by
  set K := (CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M
  have e1 : (DerivedCategory.singleFunctor (ModuleCat.{u} P) 0).obj M ≅
      DerivedCategory.Q.obj K :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} P) 0).app M
  have e2 : DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} T) 0).obj
        ((ModuleCat.extendScalars.{u, u, u} f).obj M) :=
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.extendScalars.{u, u, u} f) (ComplexShape.up ℤ) 0).app M) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} T) 0).app _).symm
  exact IsPseudoCoherent.ofIso
    ((isPseudoCoherentFrom_and_isPseudoCoherent_of_faithfullyFlat_baseChange.{u, u, u}
      f hf K 0).2 (IsPseudoCoherent.ofIso h e2.symm)) e1.symm

/-- A module isomorphic to a pseudo-coherent one is pseudo-coherent. -/
theorem IsModulePseudoCoherent.ofIso {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (e : M ≅ N)
    (hM : IsModulePseudoCoherent (R := R) M) : IsModulePseudoCoherent (R := R) N :=
  IsPseudoCoherent.ofIso hM ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso e)

/-- If `I` is pseudo-coherent and `P → T` is flat, `I T` is pseudo-coherent. -/
private theorem isModulePseudoCoherent_map {P T : Type u} [CommRing P] [CommRing T] (f : P →+* T)
    (hf : f.Flat) (I : Ideal P) (h : IsModulePseudoCoherent (R := P) I) :
    IsModulePseudoCoherent (R := T) (I.map f) :=
  .ofIso (extendScalarsIdealIso f hf I) ((extensionScalars_preserves_pseudoCoherent f hf _).2 h)

/-- If `I T` is pseudo-coherent and `P → T` is faithfully flat, `I` is pseudo-coherent. -/
private theorem isModulePseudoCoherent_of_map {P T : Type u} [CommRing P] [CommRing T]
    (f : P →+* T) (hf : f.FaithfullyFlat) (I : Ideal P)
    (h : IsModulePseudoCoherent (R := T) (I.map f)) :
    IsModulePseudoCoherent (R := P) I :=
  isModulePseudoCoherent_of_extendScalars_of_faithfullyFlat f hf _
    (.ofIso (extendScalarsIdealIso f hf.flat I).symm h)

end DCAG.PseudoCoherence

namespace DCAG.PseudoCoherent

open PrimeSpectrum

/-- The quotient `P_f ⧸ I P_f` is the localization of `P ⧸ I` at the image of `f`. -/
def quotientMapAwayAlgEquiv {P : Type u} [CommRing P] (I : Ideal P) (f : P)
    (Pf : Type u) [CommRing Pf] [Algebra P Pf] [IsLocalization.Away f Pf] :
    (Pf ⧸ I.map (algebraMap P Pf)) ≃ₐ[P ⧸ I]
      Localization.Away (Ideal.Quotient.mk I f) := by
  have hsub : Algebra.algebraMapSubmonoid (P ⧸ I) (Submonoid.powers f) =
      Submonoid.powers (Ideal.Quotient.mk I f) := Submonoid.map_powers _ f
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid (P ⧸ I) (Submonoid.powers f))
      (TensorProduct P (P ⧸ I) Pf) := IsLocalization.tensor Pf (Submonoid.powers f)
  have h2 : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I f))
      (Pf ⧸ I.map (algebraMap P Pf)) := by
    rw [← hsub]
    exact IsLocalization.isLocalization_of_algEquiv _
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Pf I).symm
  exact IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I f)) _ _

/-- Let `P → T` be flat with `D(f)` in the image of `Spec T`. Then `P_f → T_f` is faithfully flat.
-/
private theorem faithfullyFlat_away {P T : Type u} [CommRing P] [CommRing T] [Algebra P T]
    [Module.Flat P T] (f : P)
    (hf : (basicOpen f : Set (PrimeSpectrum P)) ⊆ Set.range (comap (algebraMap P T))) :
    (IsLocalization.Away.map (Localization.Away f) (Localization.Away (algebraMap P T f))
      (algebraMap P T) f).FaithfullyFlat := by
  let Pf := Localization.Away f
  let Tf := Localization.Away (algebraMap P T f)
  let : Algebra Pf Tf := (IsLocalization.Away.map Pf Tf (algebraMap P T) f).toAlgebra
  have : IsScalarTower P Pf Tf := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change _ = IsLocalization.Away.map Pf Tf (algebraMap P T) f (algebraMap P Pf x)
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply P T Tf x
  have : Module.Flat P Tf := .trans P T Tf
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨(Module.flat_iff_of_isLocalization Pf (Submonoid.powers f) Tf).2 this, fun p ↦ ?_⟩
  have hp : comap (algebraMap P Pf) p ∈ (basicOpen f : Set (PrimeSpectrum P)) :=
    localization_away_comap_range Pf f ▸ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hf hp
  obtain ⟨q', rfl⟩ : q ∈ Set.range (comap (algebraMap T Tf)) := by
    rw [localization_away_comap_range Tf (algebraMap P T f)]
    exact fun h ↦ hp (hq ▸ h)
  refine ⟨q', localization_comap_injective Pf (Submonoid.powers f) (Eq.trans ?_ hq)⟩
  change comap (algebraMap P Pf) (comap (algebraMap Pf Tf) q') = _
  rw [← comap_comp_apply, ← comap_comp_apply, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq]

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] [Module.Flat R P]
  [Algebra.FinitePresentation R P] (I : Ideal P)

/-- If `I P_f` is pseudo-coherent, the localization of `P ⧸ I` at `f` is pseudo-coherent over `R`.
-/
private theorem pseudoCoherent_away_quotient (f : P)
    (h : DCAG.PseudoCoherence.IsModulePseudoCoherent (R := Localization.Away f)
      (I.map (algebraMap P (Localization.Away f)))) :
    Algebra.PseudoCoherent R (Localization.Away (Ideal.Quotient.mk I f)) := by
  let Pf := Localization.Away f
  have : Algebra.FinitePresentation P Pf := IsLocalization.Away.finitePresentation f
  have : Module.Flat R Pf := .trans R P Pf
  have : Algebra.FinitePresentation R Pf := .trans R P Pf
  have hq : Algebra.PseudoCoherent R (Pf ⧸ I.map (algebraMap P Pf)) :=
    (Algebra.pseudoCoherent_quotient_iff_isModulePseudoCoherent _).2 h
  have : IsScalarTower R (P ⧸ I) (Pf ⧸ I.map (algebraMap P Pf)) :=
    .of_algebraMap_eq fun r ↦ congrArg (Ideal.Quotient.mk _)
      (IsScalarTower.algebraMap_apply R P Pf r)
  exact hq.equiv ((quotientMapAwayAlgEquiv I f Pf).restrictScalars R)

/-- Let `T` be flat of finite presentation over `P`, with `D(f)` in the image of `Spec T`. If
`T ⧸ I T` is pseudo-coherent over `R`, so is the localization of `P ⧸ I` at `f`. -/
private theorem pseudoCoherent_away_quotient_of_flat {T : Type u} [CommRing T] [Algebra P T]
    [Algebra R T] [IsScalarTower R P T] [Module.Flat P T] [Algebra.FinitePresentation P T] (f : P)
    (hf : (basicOpen f : Set (PrimeSpectrum P)) ⊆ Set.range (comap (algebraMap P T)))
    (hT : Algebra.PseudoCoherent R (T ⧸ I.map (algebraMap P T))) :
    Algebra.PseudoCoherent R (Localization.Away (Ideal.Quotient.mk I f)) := by
  have : Module.Flat R T := .trans R P T
  have : Algebra.FinitePresentation R T := .trans R P T
  have h := DCAG.PseudoCoherence.isModulePseudoCoherent_map
    (algebraMap T (Localization.Away (algebraMap P T f)))
    (RingHom.flat_algebraMap_iff.2 inferInstance)
    (I.map (algebraMap P T)) ((Algebra.pseudoCoherent_quotient_iff_isModulePseudoCoherent _).1 hT)
  refine pseudoCoherent_away_quotient I f
    (DCAG.PseudoCoherence.isModulePseudoCoherent_of_map _ (faithfullyFlat_away f hf) _ ?_)
  rwa [Ideal.map_map, IsLocalization.Away.map, IsLocalization.map_comp, ← Ideal.map_map]

/-- Let `A'` be syntomic over `P ⧸ I` and pseudo-coherent over `R`. Around every point of the image
of `Spec A'` the ring `P ⧸ I` is pseudo-coherent over `R`. -/
private theorem exists_pseudoCoherent_away {A' : Type u} [CommRing A'] [Algebra (P ⧸ I) A']
    [Algebra P A'] [IsScalarTower P (P ⧸ I) A'] [Algebra R A'] [IsScalarTower R P A']
    [Algebra.Syntomic (P ⧸ I) A'] [h : Algebra.PseudoCoherent R A'] (p : PrimeSpectrum A') :
    ∃ a ∉ (comap (algebraMap (P ⧸ I) A') p).asIdeal,
      Algebra.PseudoCoherent R (Localization.Away a) := by
  obtain ⟨s, hs, hT⟩ := Algebra.Syntomic.exists_span_eq_top_algEquiv_quotient (R := P) I (S := A')
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ s, g ∉ p.asIdeal := by
    by_contra hc
    push Not at hc
    exact p.isPrime.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  obtain ⟨T, _, _, _, ⟨ε⟩⟩ := hT g hg
  have : Algebra.Syntomic P T := .of_isRelativeGlobalCompleteIntersection P T
  let : Algebra R T := ((algebraMap P T).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P T := .of_algebraMap_eq fun _ ↦ rfl
  have hU : IsOpen (Set.range (comap (algebraMap P T))) := by
    rw [← Set.image_univ]
    exact primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation P T _ isOpen_univ
  obtain ⟨p', rfl⟩ : p ∈ Set.range (comap (algebraMap A' (Localization.Away g))) := by
    rwa [localization_away_comap_range (Localization.Away g) g]
  have hp : comap (algebraMap P (Localization.Away g)) p' ∈ Set.range (comap (algebraMap P T)) := by
    refine ⟨comap (algebraMap T (T ⧸ I.map (algebraMap P T))) (comap (ε : _ →+* _) p'), ?_⟩
    rw [← comap_comp_apply, ← comap_comp_apply, ← IsScalarTower.algebraMap_eq P T]
    exact congr(comap $(RingHom.ext ε.commutes) p')
  obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  refine ⟨Ideal.Quotient.mk I f, fun hfp ↦ hpf ?_, pseudoCoherent_away_quotient_of_flat I f hf ?_⟩
  · change algebraMap P (Localization.Away g) f ∈ p'.asIdeal
    rwa [IsScalarTower.algebraMap_apply P A', IsScalarTower.algebraMap_apply P (P ⧸ I) A']
  · have : IsScalarTower R P (Localization.Away g) := .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A', IsScalarTower.algebraMap_apply R P A',
        ← IsScalarTower.algebraMap_apply P A']
    have : IsScalarTower R P (T ⧸ I.map (algebraMap P T)) := .of_algebraMap_eq fun _ ↦ rfl
    exact (h.trans (.of_isLocalizationAway (Localization.Away g) g)).equiv
      (ε.symm.restrictScalars R)

/-- The result for `A = P ⧸ I`. -/
private theorem pseudoCoherent_quotient_of_syntomic (A' : Type u) [CommRing A'] [Algebra (P ⧸ I) A']
    [Algebra P A'] [IsScalarTower P (P ⧸ I) A'] [Algebra R A'] [IsScalarTower R P A']
    [Algebra.Syntomic (P ⧸ I) A'] [Module.FaithfullyFlat (P ⧸ I) A']
    [Algebra.PseudoCoherent R A'] : Algebra.PseudoCoherent R (P ⧸ I) := by
  let G : Set (P ⧸ I) := {a | Algebra.PseudoCoherent R (Localization.Away a)}
  have hG : Ideal.span G = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hGm⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨p, hp⟩ := comap_surjective_of_faithfullyFlat (A := P ⧸ I) (B := A') ⟨m, hm.isPrime⟩
    obtain ⟨a, ha, h⟩ := exists_pseudoCoherent_away (R := R) I p
    exact ha (hp ▸ hGm (Ideal.subset_span h))
  obtain ⟨t, htG, ht⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : P ⧸ I) ∈ Ideal.span G from hG ▸ Submodule.mem_top)
  refine .of_span_eq_top_target (fun a : (t : Set (P ⧸ I)) ↦ (a : P ⧸ I)) ?_ fun a ↦ htG a.2
  rwa [Ideal.eq_top_iff_one, Subtype.range_coe]

/-- Let `A → A'` be syntomic and faithfully flat. If `A'` is pseudo-coherent over `R`, so is `A`.
See also [EGA, IV 17.7.5]. -/
theorem _root_.Algebra.PseudoCoherent.of_syntomic_faithfullyFlat
    {R A : Type u} (A' : Type u) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [Algebra.Syntomic A A'] [Module.FaithfullyFlat A A']
    [h : Algebra.PseudoCoherent R A'] : Algebra.PseudoCoherent R A := by
  have hA : (algebraMap R A).FiniteType :=
    RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
      (IsScalarTower.algebraMap_eq R A A' ▸ RingHom.finiteType_algebraMap.2 inferInstance)
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
      (RingHom.finitePresentation_algebraMap.2 inferInstance)
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (RingHom.finiteType_algebraMap.1 hA)
  let P := MvPolynomial (Fin n) R
  let e : (P ⧸ RingHom.ker π) ≃ₐ[R] A := Ideal.quotientKerAlgEquivOfSurjective hπ
  let : Algebra (P ⧸ RingHom.ker π) A := e.toRingHom.toAlgebra
  let : Algebra (P ⧸ RingHom.ker π) A' := ((algebraMap A A').comp e.toRingHom).toAlgebra
  have : IsScalarTower (P ⧸ RingHom.ker π) A A' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra P A' := ((algebraMap (P ⧸ RingHom.ker π) A').comp (algebraMap P _)).toAlgebra
  have : IsScalarTower P (P ⧸ RingHom.ker π) A' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R P A' := .of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R A A' r).trans (congrArg _ (e.commutes r).symm)
  have hb : Function.Bijective (algebraMap (P ⧸ RingHom.ker π) A) := e.bijective
  have : Algebra.Smooth (P ⧸ RingHom.ker π) A :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ A) hb)
  have : Algebra.Syntomic (P ⧸ RingHom.ker π) A := Algebra.Smooth.syntomic _ _
  have : Algebra.Syntomic (P ⧸ RingHom.ker π) A' := .comp _ A A'
  have : Module.FaithfullyFlat (P ⧸ RingHom.ker π) A' := RingHom.faithfullyFlat_algebraMap_iff.1
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ (.of_bijective hb)
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance))
  exact (pseudoCoherent_quotient_of_syntomic (RingHom.ker π) A').equiv e

end DCAG.PseudoCoherent

end
