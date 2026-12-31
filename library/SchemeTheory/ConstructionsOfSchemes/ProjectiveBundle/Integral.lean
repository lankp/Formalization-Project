/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.IsoDerived
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.MovingLemma.ProjectiveLineBridge
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineIntegral
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier

/-!
# Projective bundles of rank two over an integral scheme

## Main results

* `DCAG.RelativeProj.isIntegral_projectiveBundle`: the projective bundle of a finite locally free
  module of rank two on an integral scheme is integral.
* `DCAG.RelativeProj.pullback_map_comp_tautologicalDatumUniv_ne_zero`: the hyperplane section of a
  nonzero morphism to such a module is not zero.
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

open DCAG.SymGraded

/-- A scheme with a surjective morphism to an integral scheme `S` is integral, if every point of `S`
has an open neighbourhood with integral preimage. -/
theorem _root_.AlgebraicGeometry.isIntegral_of_forall_exists_isIntegral_preimage {P S : Scheme.{u}}
    [IsIntegral S] (p : P ⟶ S) (h : ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ IsIntegral ↑(p ⁻¹ᵁ U))
    [Surjective p] : IsIntegral P := by
  choose U hU hi using h
  have hc : TopologicalSpace.IsOpenCover fun x ↦ p ⁻¹ᵁ U x :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun y _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨p y, hU _⟩)
  have : PreirreducibleSpace P := by
    refine PreirreducibleSpace.of_isOpenCover (U := fun x ↦ p ⁻¹ᵁ U x) (fun x y _ ↦ ?_) hc
      fun x ↦ @IrreducibleSpace.toPreirreducibleSpace _ _
        (@irreducibleSpace_of_isIntegral _ (hi x))
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (U x).2 (U y).2 ⟨x, hU x⟩ ⟨y, hU y⟩
    obtain ⟨w, rfl⟩ := p.surjective z
    exact fun hd ↦ hd.le_bot (show w ∈ (p ⁻¹ᵁ U x) ⊓ (p ⁻¹ᵁ U y) from ⟨hz.1, hz.2⟩)
  have : Nonempty P := (p.surjective (Classical.arbitrary S)).nonempty
  have : IrreducibleSpace P := ⟨inferInstance⟩
  have : IsReduced P := by
    exact @IsReduced.of_openCover P (P.openCoverOfIsOpenCover _ hc)
      fun x ↦ @isReduced_of_isIntegral _ (hi x)
  exact isIntegral_of_irreducibleSpace_of_isReduced P

/-- A scheme isomorphic to an integral scheme is integral. -/
theorem _root_.AlgebraicGeometry.IsIntegral.of_schemeIso {A B : Scheme.{u}} (hA : IsIntegral A)
    (e : A ≅ B) : IsIntegral B :=
  have : Nonempty B := ⟨e.hom (Classical.arbitrary A)⟩
  isIntegral_of_isOpenImmersion e.inv

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]

/-- The projective bundle of a finite locally free module of rank two on an integral scheme is
integral. -/
theorem isIntegral_projectiveBundle [IsIntegral S]
    (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) : IsIntegral (projectiveBundle S E) := by
  have := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff E (1 + 1)).mp hE
  have h (x : S) := DCAG.ProjectiveBundle.exists_iso_morphismRestrict_free E
      (isQuasicoherentPieces_of_isQuasicoherent E) 1 x
  have hs : Surjective (symGradedBundle E).toBase :=
    DCAG.ProjectiveBundle.IsLocallyProjectiveSpace.surjective (m := 1) fun x ↦ by
      obtain ⟨U, hxU, Φ, h⟩ := h x
      refine ⟨U, hxU, Φ.symm ≪≫ projectiveBundleIsoProjectiveSpace (X := U.toScheme) 1, ?_⟩
      rw [Iso.trans_hom, Category.assoc]
      exact (Iso.inv_comp_eq _).2 ((projectiveBundleIsoProjectiveSpace_hom_comp_fst 1).trans h.symm)
  have : IsIntegral (symGradedBundle E).scheme := by
    refine isIntegral_of_forall_exists_isIntegral_preimage (symGradedBundle E).toBase fun x ↦ ?_
    obtain ⟨U, hxU, Φ, -⟩ := h x
    have : Nonempty U := ⟨x, hxU⟩
    exact ⟨U, hxU, (((DCAG.Chow.isIntegral_relativeProjectiveLine U.toScheme).of_schemeIso
      (ProjectiveLineBridge.relativeProjectiveLineIsoProjectiveSpaceOver U.toScheme)).of_schemeIso
      (projectiveBundleIsoProjectiveSpace (X := U.toScheme) 1).symm).of_schemeIso Φ⟩
  exact this.of_schemeIso (bundlePresentationIso E)
end DCAG.RelativeProj

/-- Let `b` be an isomorphism.  A composition of the pullback along `p'` of a morphism `t` with a
morphism `g` is zero, if its pullback along `b` is. -/
private theorem AlgebraicGeometry.Scheme.Modules.pullback_map_comp_eq_zero_of_isIso
    {P P' S : Scheme.{u}} (b : P ⟶ P') [IsIso b] (p' : P' ⟶ S) (p : P ⟶ S) (h : b ≫ p' = p)
    {N E : S.Modules}
    (t : N ⟶ E) {T : P'.Modules} (g : (Scheme.Modules.pullback p').obj E ⟶ T)
    (H : (Scheme.Modules.pullback p).map t ≫ (Scheme.Modules.pullbackCongr h).inv.app E ≫
      (Scheme.Modules.pullbackComp b p').inv.app E ≫ (Scheme.Modules.pullback b).map g = 0) :
    (Scheme.Modules.pullback p').map t ≫ g = 0 := by
  have :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isIso_pullbackPushforwardAdjunction_unit b
  have : (Scheme.Modules.pullback b).Faithful :=
    (Scheme.Modules.pullbackPushforwardAdjunction _).faithful_L_of_mono_unit_app
  refine (Scheme.Modules.pullback b).map_injective ?_
  have n₁ := (Scheme.Modules.pullbackCongr h).inv.naturality t
  have n₂ := (Scheme.Modules.pullbackComp b p').inv.naturality t
  simp only [Functor.comp_map] at n₂
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp] at H
  rw [Functor.map_zero]
  exact (Preadditive.IsIso.comp_left_eq_zero ((Scheme.Modules.pullbackComp b p').inv.app N) _).1
    ((Preadditive.IsIso.comp_left_eq_zero ((Scheme.Modules.pullbackCongr h).inv.app N) _).1 H)

/-- Let `L ⊣ R` and let `ψ : A ⟶ R T` be an isomorphism.  A morphism `t` to an object isomorphic to
`A` is zero, if the composition of `L t` with the transpose of `ψ` is. -/
private theorem CategoryTheory.Adjunction.eq_zero_of_map_comp_eq_zero {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C} [L.Additive]
    (adj : L ⊣ R) {N E A : C} {T : D} (t : N ⟶ E) (g : E ⟶ A) (ψ : A ⟶ R.obj T) (hg : IsIso g)
    (hψ : IsIso ψ) (h : L.map t ≫ L.map g ≫ (adj.homEquiv _ _).symm ψ = 0) : t = 0 := by
  have h' : (adj.homEquiv _ _).symm (t ≫ g ≫ ψ) = (adj.homEquiv _ _).symm 0 := by
    rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm, h]
    simp [Adjunction.homEquiv_counit]
  exact zero_of_comp_mono _ ((adj.homEquiv _ _).symm.injective h')

namespace DCAG.RelativeProj

open DCAG.SymGraded

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]

/-- The hyperplane section of a nonzero morphism `t : N ⟶ E` to a finite locally free module of rank
two is not zero. -/
theorem pullback_map_comp_tautologicalDatumUniv_ne_zero
    (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) {N : S.Modules} {t : N ⟶ E} (ht : t ≠ 0) :
    (Scheme.Modules.pullback (projectiveBundleToBase S E)).map t ≫ tautologicalDatumUniv E ≠ 0 := by
  intro h
  have h₁ := Scheme.Modules.pullback_map_comp_eq_zero_of_isIso (bundlePresentationIso E).inv
    (symGradedBundle E).toBase _ (bundlePresentationIso_inv_comp_toBase E) t
    (DCAG.ProjectiveBundleSplitting.tautologicalMap E
      (isQuasicoherentPieces_of_isQuasicoherent E)) h
  have hψ := DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isIso_psi E
    (isQuasicoherentPieces_of_isQuasicoherent E)
    (projectiveBundleTwistData E (isQuasicoherentPieces_of_isQuasicoherent E)) one_pos hE 1
  exact ht ((Scheme.Modules.pullbackPushforwardAdjunction
    (symGradedBundle E).toBase).eq_zero_of_map_comp_eq_zero t
      (Scheme.Modules.symmetricAlgebraGen S E)
      ((projectiveBundleTwistData E (isQuasicoherentPieces_of_isQuasicoherent E)).ψ 1)
      (Scheme.Modules.isIso_symmetricAlgebraGen S E) hψ h₁)
end DCAG.RelativeProj
