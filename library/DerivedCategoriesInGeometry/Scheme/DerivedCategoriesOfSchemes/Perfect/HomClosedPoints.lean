/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorTorAmplitudeOver
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectOnAffineOpens
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# Perfect complexes and morphisms into the residue fields of closed points

Let `X` be a Noetherian Jacobson scheme and `E ∈ D^b_coh(X)`.  If for each closed point
`i : Spec κ(x) ⟶ X` the groups `Hom(E, i_*𝒪[n])` vanish for all large `n`, then `E` is perfect.  By
adjunction the derived fibre `Li^*E` is then bounded below, and perfectness is tested on derived
fibres at the closed points ([Stacks, Tag 068W]).

## Main results

* `DerivedCategory.isZero_homology_of_subsingleton_hom_shift`: over a field `L`, if
  `Hom(P, L[n]) = 0` then `H^{-n}(P) = 0`.
* `AlgebraicGeometry.Scheme.Modules.isPerfect_of_forall_hom_pushforward_residueField_shift`: the
  criterion.

## References

* [Bal09] M. R. Ballard, *Equivalences of derived categories of sheaves on quasi-projective
  schemes*, Lemma 3.14.
* [Stacks Project, Tag 068W](https://stacks.math.columbia.edu/tag/068W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open DCAG.AlgebraicGeometry.ProperSupportCoherent

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Over a field `L`, if `Hom(P, L[n]) = 0` then `H^{-n}(P) = 0`: the module `L` is injective, so
`Hom(P, L[n])` is the dual of `H^{-n}(P)` (AxiomMath's
`DerivedCategory.bijective_homologyFunctor_map_singleFunctor_of_injective`). -/
theorem DerivedCategory.isZero_homology_of_subsingleton_hom_shift {L : Type u} [Field L]
    (P : DerivedCategory (ModuleCat.{u} L)) (n : ℤ)
    (h : Subsingleton (P ⟶ ((singleFunctor (ModuleCat.{u} L) 0).obj (ModuleCat.of L L))⟦n⟧)) :
    IsZero ((homologyFunctor (ModuleCat.{u} L) (-n)).obj P) := by
  let I := ModuleCat.of L L
  have : Injective I := (Module.injective_iff_injective_object L L).1
    (Module.injective_of_isSemisimpleRing L L)
  have hsub : Subsingleton (P⟦-n⟧ ⟶ (singleFunctor (ModuleCat.{u} L) 0).obj I) :=
    have : Subsingleton (P ⟶ (shiftEquiv (DerivedCategory (ModuleCat.{u} L)) n).symm.inverse.obj
      ((singleFunctor (ModuleCat.{u} L) 0).obj I)) := h
    ((shiftEquiv (DerivedCategory (ModuleCat.{u} L)) n).symm.toAdjunction.homEquiv P _).subsingleton
  have hsub' : Subsingleton ((homologyFunctor (ModuleCat.{u} L) 0).obj (P⟦-n⟧) ⟶ I) :=
    have := (bijective_homologyFunctor_map_singleFunctor_of_injective (P⟦-n⟧) I 0).2.subsingleton
    have : Subsingleton ((homologyFunctor (ModuleCat.{u} L) 0).obj (P⟦-n⟧) ⟶
      (singleFunctor (ModuleCat.{u} L) 0 ⋙ homologyFunctor (ModuleCat.{u} L) 0).obj I) := this
    (((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} L) 0).app I).homToEquiv).symm.subsingleton
  have hz : IsZero ((homologyFunctor (ModuleCat.{u} L) 0).obj (P⟦-n⟧)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun x ↦
      (Module.forall_dual_apply_eq_zero_iff L x).1 fun φ ↦ ?_
    exact congrArg (fun f ↦ f.hom x) (hsub'.elim (ModuleCat.ofHom φ) 0)
  exact hz.of_iso (((homologyFunctor (ModuleCat.{u} L) 0).shiftIso (-n) 0 (-n) (by lia)).app P).symm

namespace AlgebraicGeometry.Scheme.Modules

/-- `M ↦ M~` is faithful on derived categories: the unit `M ⟶ RΓ(Spec L, M~)` is an isomorphism
([Stacks, Tag 06Z0]). -/
instance instFaithfulMapDerivedCategoryTilde (L : CommRingCat.{u}) :
    (tilde.functor L).mapDerivedCategory.Faithful := by
  have := isIso_derivedTildeGlobalSectionsAdjunction_unit L
  exact (Adjunction.fullyFaithfulLOfIsIsoUnit
    (derivedTildeGlobalSectionsAdjunction L).val).faithful

/-- For `P` pseudo-coherent on `Spec κ(x)`, if `Hom(P, 𝒪[n]) = 0` then `H^{-n}(P) = 0`. -/
theorem isZero_homology_of_subsingleton_hom_derivedUnitObject_shift (X : Scheme.{u}) (x : X)
    (P : DerivedCategory (Spec (X.residueField x)).Modules)
    (hP : RingedSpace.IsPseudoCoherent (X := (Spec (X.residueField x)).toRingedSpace) P) (n : ℤ)
    (h : Subsingleton (P ⟶ (derivedUnitObject (Spec (X.residueField x)))⟦n⟧)) :
    IsZero ((homologyFunctor (Spec (X.residueField x)).Modules (-n)).obj P) := by
  obtain ⟨M, -, ⟨e⟩⟩ := RingedSpace.exists_isPseudoCoherent_iso_mapDerivedCategory_tilde _ P hP
  let T := tilde.functor (X.residueField x)
  let F := T.mapDerivedCategory
  let S := (singleFunctor (ModuleCat.{u} (X.residueField x)) 0).obj
    (ModuleCat.of (X.residueField x) (X.residueField x))
  let s : F.obj (S⟦n⟧) ≅ (derivedUnitObject (Spec (X.residueField x)))⟦n⟧ :=
    (F.commShiftIso n).app S ≪≫ (shiftFunctor _ n).mapIso
      ((T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ (singleFunctor _ 0).mapIso tildeSelf)
  have hM : Subsingleton (M ⟶ S⟦n⟧) := ⟨fun a b ↦ F.map_injective
    ((cancel_mono s.hom).1 ((cancel_epi e.inv).1 (h.elim _ _)))⟩
  have hz := DerivedCategory.isZero_homology_of_subsingleton_hom_shift M n hM
  exact (T.map_isZero hz).of_iso ((homologyFunctor _ (-n)).mapIso e.symm ≪≫
    (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso T (-n)).app M)

/-- Let `E` be pseudo-coherent and `i : Spec κ(x) ⟶ X` the inclusion of a point.  If
`Hom(E, i_*𝒪[n]) = 0`, then `H^{-n}(Li^*E) = 0`. -/
theorem isZero_homology_derivedPullback_fromSpecResidueField (X : Scheme.{u}) (x : X)
    (E : DerivedCategory X.Modules) (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E)
    (n : ℤ) (h : Subsingleton (E ⟶ ((derivedPushforward (X.fromSpecResidueField x)).obj
      (derivedUnitObject (Spec (X.residueField x))))⟦n⟧)) :
    IsZero ((homologyFunctor (Spec (X.residueField x)).Modules (-n)).obj
      ((derivedPullback (X.fromSpecResidueField x)).obj E)) := by
  let i := X.fromSpecResidueField x
  refine isZero_homology_of_subsingleton_hom_derivedUnitObject_shift X x _
    (AlgebraicGeometry.DerivedFibreBetti.isPseudoCoherent_derivedPullback i E hE) n ?_
  let e : (derivedPushforward i).obj ((derivedUnitObject (Spec (X.residueField x)))⟦n⟧) ≅
      ((derivedPushforward i).obj (derivedUnitObject (Spec (X.residueField x))))⟦n⟧ :=
    ((derivedPushforward i).commShiftIso n).app _
  exact @Equiv.subsingleton _ _
    (((derivedPullbackPushforwardAdjunction i).homEquiv E _).trans e.homToEquiv) h

/-- If `M~` lies in degrees `≥ a`, so does `M`. -/
theorem isGE_of_isGE_mapDerivedCategory_tilde (A : CommRingCat.{u})
    (M : DerivedCategory (ModuleCat.{u} A)) (a : ℤ)
    (h : ((tilde.functor A).mapDerivedCategory.obj M).IsGE a) : M.IsGE a := by
  rw [isGE_iff] at h ⊢
  intro i hi
  have hz := (h i hi).of_iso ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso
    (tilde.functor A) i).app M).symm
  exact (IsZero.iff_id_eq_zero _).2 ((tilde.functor A).map_injective (hz.eq_of_src _ _))

/-- The derived restriction of a bounded below complex to an affine open is bounded below. -/
theorem isGE_of_iso_derivedPullback_fromSpec {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (E : DerivedCategory X.Modules) (M : DerivedCategory (ModuleCat.{u} Γ(X, W))) (a : ℤ)
    (e : (tilde.functor Γ(X, W)).mapDerivedCategory.obj M ≅ (derivedPullback hW.fromSpec).obj E)
    (ha : E.IsGE a) : M.IsGE a := by
  have := hW.isOpenImmersion_fromSpec
  refine isGE_of_isGE_mapDerivedCategory_tilde _ M a
    ((isGE_iff _ a).2 fun j hj ↦ IsZero.of_iso ?_ ((homologyFunctor _ j).mapIso e))
  exact ((Scheme.Modules.pullback hW.fromSpec).map_isZero ((isGE_iff E a).1 ha j hj)).of_iso
    ((homologyDerivedPullbackIso hW.fromSpec j).app E)

/-- A closed point of an affine open of a Jacobson scheme is closed. -/
theorem isClosed_singleton_fromSpec {X : Scheme.{u}} [JacobsonSpace X] {W : X.Opens}
    (hW : IsAffineOpen W) (m : MaximalSpectrum Γ(X, W)) :
    IsClosed {hW.fromSpec (m.toPrimeSpectrum : Spec Γ(X, W))} := by
  have := hW.isOpenImmersion_fromSpec
  let p : Spec Γ(X, W) := m.toPrimeSpectrum
  have hp : IsClosed {p} := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m.isMaximal
  have h := hp.isLocallyClosed.image hW.fromSpec.isOpenEmbedding.isInducing
    hW.fromSpec.isOpenEmbedding.isOpen_range.isLocallyClosed
  rw [Set.image_singleton] at h
  exact isClosed_singleton_of_isLocallyClosed_singleton h

/-- Let `M ∈ D(Γ(X, W))` be pseudo-coherent with `M~ ≅ E|_W`, for an affine open `W`.  The derived
fibre of `M` at a point `p` of `W` vanishes in degree `j` if that of `E` does. -/
theorem isZero_derivedFibreHomology_of_iso {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (E : DerivedCategory X.Modules) (M : DerivedCategory (ModuleCat.{u} Γ(X, W)))
    (hM : DCAG.PseudoCoherence.IsPseudoCoherent M)
    (e : (tilde.functor Γ(X, W)).mapDerivedCategory.obj M ≅ (derivedPullback hW.fromSpec).obj E)
    (p : PrimeSpectrum Γ(X, W)) (j : ℤ)
    (hz : IsZero ((homologyFunctor (Spec (X.residueField (hW.fromSpec p))).Modules j).obj
      ((derivedPullback (X.fromSpecResidueField (hW.fromSpec p))).obj E))) :
    IsZero ((homologyFunctor (ModuleCat.{u} p.asIdeal.ResidueField) j).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (algebraMap Γ(X, W) p.asIdeal.ResidueField)).functor.obj M)) := by
  have hfin := DCAG.Perfect.finiteDimensional_derivedFibreHomology p.asIdeal M hM j
  refine @ModuleCat.isZero_of_subsingleton _ _ _
    ((Module.finrank_zero_iff (R := p.asIdeal.ResidueField)).1 ?_)
  have h₁ := finrank_derivedFibreHomology_eq M p j
  have h₂ := AlgebraicGeometry.DerivedFibreBetti.finrank_residueFibre_eq hW.fromSpec E p j
  have h₃ := (((moduleSpecΓFunctor (R := (Spec Γ(X, W)).residueField p)).mapIso
    ((homologyFunctor _ j).mapIso ((derivedPullback ((Spec Γ(X, W)).fromSpecResidueField
      p)).mapIso e))).toLinearEquiv).finrank_eq
  have := ModuleCat.subsingleton_of_isZero
    ((moduleSpecΓFunctor (R := X.residueField (hW.fromSpec p))).map_isZero hz)
  exact h₁.trans (h₃.trans (h₂.trans (@Module.finrank_zero_of_subsingleton _ _ _ _ _ _ this)))

/-- Let `E ∈ D(𝒪_X)` be bounded below and `M ∈ D(Γ(X, W))` pseudo-coherent with `M~ ≅ E|_W`, for an
affine open `W`.  If for every closed point of `W` the derived fibre of `E` is zero in all
sufficiently low degrees, then `M` is perfect. -/
theorem isPerfect_of_forall_isZero_derivedFibre {X : Scheme.{u}} {W : X.Opens}
    (hW : IsAffineOpen W) (E : DerivedCategory X.Modules)
    (M : DerivedCategory (ModuleCat.{u} Γ(X, W)))
    (hM : DCAG.PseudoCoherence.IsPseudoCoherent M)
    (e : (tilde.functor Γ(X, W)).mapDerivedCategory.obj M ≅ (derivedPullback hW.fromSpec).obj E)
    (a : ℤ) (ha : E.IsGE a)
    (h : ∀ m : MaximalSpectrum Γ(X, W), ∃ n₀ : ℤ, ∀ j < n₀,
      IsZero ((homologyFunctor
        (Spec (X.residueField (hW.fromSpec m.toPrimeSpectrum))).Modules j).obj
        ((derivedPullback (X.fromSpecResidueField (hW.fromSpec m.toPrimeSpectrum))).obj E))) :
    DCAG.Perfect.IsPerfect M := by
  have hMa := isGE_of_iso_derivedPullback_fromSpec hW E M a e ha
  open DCAG.Perfect in
  obtain ⟨-, h₁, -, h₂, h₃⟩ :=
    isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u} M hM
  refine (h₃ ⟨a, hMa⟩).2 (h₁.2 (h₂.2 fun m ↦ ?_))
  obtain ⟨n₀, hn₀⟩ := h m
  exact ⟨n₀, fun j hj ↦
    isZero_derivedFibreHomology_of_iso hW E M hM e m.toPrimeSpectrum j (hn₀ j hj)⟩

/-- **Perfectness is tested on morphisms into the residue fields of the closed points.**  Let `X` be
a Noetherian Jacobson scheme, for example of finite type over a field, and `E ∈ D^b_coh(X)`.  If for
each closed point `x`, with `i : Spec κ(x) ⟶ X`, one has `Hom(E, i_*𝒪[n]) = 0` for all large `n`,
then `E` is perfect ([Bal09, proof of Lemma 3.14]). -/
theorem isPerfect_of_forall_hom_pushforward_residueField_shift (X : Scheme.{u}) [IsNoetherian X]
    [JacobsonSpace X] (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (h : ∀ x : X, IsClosed {x} → ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → Subsingleton
      (E ⟶ ((derivedPushforward (X.fromSpecResidueField x)).obj
        (derivedUnitObject (Spec (X.residueField x))))⟦n⟧)) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) E := by
  have hpc := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent X E hE
  obtain ⟨a, ha⟩ := hE.1.1
  refine isPerfect_of_forall_isAffineOpen_fromSpec E fun W hW ↦ ?_
  have hG : RingedSpace.IsPseudoCoherent (X := (Spec Γ(X, W)).toRingedSpace)
      ((derivedPullback hW.fromSpec).obj E) :=
    AlgebraicGeometry.DerivedFibreBetti.isPseudoCoherent_derivedPullback hW.fromSpec E hpc
  obtain ⟨M, hM, ⟨eM⟩⟩ :=
    RingedSpace.exists_isPseudoCoherent_iso_mapDerivedCategory_tilde Γ(X, W) _ hG
  have hp : DCAG.Perfect.IsPerfect M := by
    refine isPerfect_of_forall_isZero_derivedFibre hW E M hM eM a ((isGE_iff E a).2 ha) fun m ↦ ?_
    let x : X := hW.fromSpec m.toPrimeSpectrum
    obtain ⟨n₀, hn₀⟩ := h x (isClosed_singleton_fromSpec hW m)
    refine ⟨-n₀ + 1, fun j hj ↦ ?_⟩
    have hz := isZero_homology_derivedPullback_fromSpecResidueField X x E hpc (-j)
      (hn₀ (-j) (by lia))
    rwa [neg_neg] at hz
  exact @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (Spec Γ(X, W)).toRingedSpace
    (HasDerivedCategory.standard _) _ _ eM ((isPerfect_tilde_iff M).2 hp)
end AlgebraicGeometry.Scheme.Modules
