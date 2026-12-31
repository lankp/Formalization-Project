/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.TwistGeneration
public import SchemeTheory.ConstructionsOfSchemes.DeRham.HodgeWeil.ProjectiveBundleLocalTrivial
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.EpiClosedImmersionFactorization
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.EpiClosedImmersionTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists

/-!
# Projective bundles of quotients of finite locally free modules, locally on the base

## Main results

* `DCAG.RelativeProj.exists_isImmersion_restrict`: locally on the base the projective bundle of a
  quotient of a finite locally free module has an immersion into a projective space, compatible with
  $\mathcal{O}(1)$.
-/

@[expose] public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolyChart

universe u

namespace DCAG.RelativeProj

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric MvPolynomial.gradedAlgebra

/-- On projective space $\mathcal{O}(-1) \otimes \mathcal{O}(1) \cong \mathcal{O}$. -/
def twistingSheafNegOneTensorIso (A : Type u) [CommRing A] (n : ℕ) :
    (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) (-1) ⊗
      ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) 1 :
      (AlgebraicGeometry.Proj (polyGrading A n)).Modules) ≅ 𝟙_ _ :=
  @asIso _ _ _ _ _ (DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin
    (polyGrading A n) (DCAG.ProjectiveSpace.SerreVanishing.adjoin_one_polyGrading A n) (-1) 1) ≪≫
  DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading A n)

variable {X : Scheme.{u}} {G Q : X.Modules} [G.IsQuasicoherent] [Q.IsQuasicoherent] (n : ℕ)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} G (n + 1)] (u : G ⟶ Q) [Epi u]

omit [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} G (n + 1)] in
/-- Let $V$ be an affine open subscheme of $X$ over which $G$ is free of rank $n + 1$.  Then the
restriction of $\mathbf{P}(G)$ to $V$ is a projective space, with the same $\mathcal{O}(1)$. -/
private theorem exists_isPullback_restrict_free {V : X.Opens} (hV : IsAffineOpen V)
    (h : ∃ U : X.Opens, V ≤ U ∧ Nonempty (G.restrict U.ι ≅
      SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin (n + 1))))) :
    ∃ (P : Scheme.{u}) (a : P ⟶ projectiveBundle X G) (b : P ⟶ V.toScheme)
      (c : P ⟶ AlgebraicGeometry.Proj (polyGrading Γ(X, V) n)), IsIso c ∧
      IsPullback a b (projectiveBundleToBase X G) V.ι ∧
      Nonempty ((Scheme.Modules.pullback c).obj
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading Γ(X, V) n) 1) ≅
        (Scheme.Modules.pullback a).obj (tautologicalDatumTwist G)) := by
  obtain ⟨U, hVU, hU⟩ := h
  obtain ⟨hF⟩ := DCAG.ProjectiveBundleFibre.nonempty_iso_pullback_of_restrict_free G _ U hU.some
    V.ι (by rwa [V.range_ι])
  let F := SheafOfModules.free (R := V.toScheme.ringCatSheaf) (ULift.{u} (Fin (n + 1)))
  have : F.IsQuasicoherent := DCAG.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free _
  obtain ⟨pr, hpr, ⟨τ⟩⟩ := DCAG.HodgeWeil.exists_isPullback_freeProjectiveBundle Γ(X, V)
    hV.isoSpec.hom n
  have : IsIso pr := hpr.isIso_fst_of_isIso
  exact ⟨projectiveBundle V.toScheme F, projectiveBundleBaseChange V.ι G F hF, _,
    (bundlePresentationIso F).inv ≫ pr, inferInstance,
    isPullback_projectiveBundleBaseChange V.ι G F hF,
    ⟨((Scheme.Modules.pullbackComp _ pr).app _).symm ≪≫
      (Scheme.Modules.pullback (bundlePresentationIso F).inv).mapIso τ ≪≫
      (tautologicalDatumTwistBaseChangeIso V.ι G F hF).symm⟩⟩

include u in
/-- Let $Q$ be a quotient of a finite locally free module of rank $n + 1$.  Every point of $X$ has
an affine open neighbourhood $U$ over which $\mathbf{P}(Q)$ has an immersion into an $n$-dimensional
projective space that pulls $\mathcal{O}(1)$ back to $\mathcal{O}(1)$. -/
theorem exists_isImmersion_restrict (x : X) : ∃ (U : X.Opens), x ∈ U ∧ IsAffineOpen U ∧
    ∃ (A : Type u) (_ : CommRing A) (i : (projectiveBundleToBase X Q ⁻¹ᵁ U).toScheme ⟶
        AlgebraicGeometry.Proj (polyGrading A n)), IsImmersion i ∧
      Nonempty ((Scheme.Modules.pullback i).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) 1) ≅
        (Scheme.Modules.pullback (projectiveBundleToBase X Q ⁻¹ᵁ U).ι).obj
          (tautologicalDatumTwist Q)) := by
  obtain ⟨V, ⟨hV, hU⟩, hxV, -⟩ :
    ∃ V : X.Opens, (IsAffineOpen V ∧ ∃ U : X.Opens, V ≤ U ∧ Nonempty (G.restrict U.ι ≅
      SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin (n + 1))))) ∧
      x ∈ V ∧ V ≤ ⊤ := Opens.isBasis_iff_nbhd.mp
    (DCAG.HodgeWeil.isBasis_affine_le_restrict_free G (n + 1)) (Opens.mem_top x)
  have hV' : IsAffineOpen V := hV
  obtain ⟨P, a, b, c, hc, sq, ⟨τ⟩⟩ := exists_isPullback_restrict_free (G := G) n hV' hU
  let W := projectiveBundleToBase X Q ⁻¹ᵁ V
  let l : W.toScheme ⟶ P := sq.lift (W.ι ≫ projectiveBundleMapOfEpi u)
    (projectiveBundleToBase X Q ∣_ V) (by
      rw [Category.assoc, projectiveBundleMapOfEpi_comp_toBase, morphismRestrict_ι])
  have hl : l ≫ a = W.ι ≫ projectiveBundleMapOfEpi u := sq.lift_fst _ _ _
  have : IsImmersion (l ≫ a) := by
    rw [hl]
    infer_instance
  have : IsImmersion l := .of_comp l a
  refine ⟨V, hxV, hV', Γ(X, V), inferInstance, l ≫ c, inferInstance, ⟨?_⟩⟩
  exact ((Scheme.Modules.pullbackComp l _).app _).symm ≪≫
    (Scheme.Modules.pullback l).mapIso τ ≪≫
    (Scheme.Modules.pullbackComp l _).app _ ≪≫ (Scheme.Modules.pullbackCongr hl).app _ ≪≫
    ((Scheme.Modules.pullbackComp W.ι _).app _).symm ≪≫
    (Scheme.Modules.pullback W.ι).mapIso (tautologicalDatumTwistMapOfEpiIso u)

end DCAG.RelativeProj
