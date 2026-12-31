/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.AffineFiber

/-!
# The pointwise supremum on the spectrum of a local ring

Let `Y` be an algebraic space, `a : U ⟶ Y` an étale morphism from a scheme and `u` a point of `U`
with image `y`.  The morphism $h \colon \operatorname{Spec}(\mathcal{O}_{U,u}) \to Y$ is flat, and
the cohomology at `y` of an object of $D_{\mathrm{qc}}(Y)$ is read on its pullback along `h`.

## Main results

* `DCAG.AlgebraicSpace.mem_supp_iff_and_supAt_eq_sup_pull_fromSpecStalkHom`: `y` is in the
  support of `K` if and only if $\mathbf{L}h^*K \neq 0$, and
  $\operatorname{sup}_y(K) = \operatorname{sup}(\mathbf{L}h^*K)$.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 5.1, proof.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `T` be an affine scheme and `m` a point of `T` in the closure of every point.  For `E` in
$D_{\mathrm{qc}}(T)$ the degrees of nonzero cohomology at `m` are those of `E`. -/
theorem mem_cohomologyDegrees_iff_of_forall_specializes {T : BigFppfOver B S hS}
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    {m : (BigFppfOver.toScheme B S hS).obj T} (hm : ∀ t, t ⤳ m)
    {E : D B S hS (yonedaSpace B S hS T)} (hE : Dqc _ E) (i : ℤ) :
    i ∈ cohomologyDegrees E ((pointsEquivScheme B S hS T).symm m) ↔
      ¬ IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS _ _) i).obj E) := by
  let M := (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS _ _) i).obj E
  have hM : M.IsQuasicoherentOnSite := hE i
  let F := representedZariskiRestriction B S hS T (yonedaSpace B S hS T).2 M
  have hF : F.IsQuasicoherent :=
    isQuasicoherent_restrictToChart B S hS (yonedaSpace B S hS T) M hM (selfChart B S hS T)
  have key (t) : i ∈ cohomologyDegrees E ((pointsEquivScheme B S hS T).symm t) ↔
      t ∈ SheafOfModules.supp F := by
    exact not_iff_not.1 ((isZero_cohomologyStalk_iff hE i t).symm.trans
      ((AddCommGrpCat.isZero_iff_subsingleton.trans not_nontrivial_iff_subsingleton.symm).trans
        (not_congr (SheafOfModules.mem_supp_iff_nontrivial_stalk F t).symm)))
  refine ⟨fun h h₀ ↦ ?_, fun h ↦ ?_⟩
  · have h' := (supportOfSheaf_eq_empty_iff_isZero B S hS (yonedaSpace B S hS T) _).2 h₀
    exact (Set.ext_iff.1 h' _).1 h
  · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 fun h' ↦
      h ((supportOfSheaf_eq_empty_iff_isZero B S hS (yonedaSpace B S hS T) _).1 h')
    obtain ⟨t, rfl⟩ := (pointsEquivScheme B S hS T).symm.surjective p
    refine (key m).2 ((mem_support_sections_iff_mem_supp_top F m).1 ?_)
    exact Module.mem_support_mono
      ((PrimeSpectrum.le_iff_specializes _ _).2
        ((hm t).map (Scheme.isoSpec ((BigFppfOver.toScheme B S hS).obj T)).hom.continuous))
      ((mem_support_sections_iff_mem_supp_top F t).2 ((key t).1 hp))

variable {Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} (a : yonedaSpace B S hS U ⟶ Y)
  (u : (BigFppfOver.toScheme B S hS).obj U)

variable {a u} (ha : Space.IsEtale B S hS a.hom) {y : Pts Y} (hu : ChartPoint B S hS U a.hom u y)

include ha hu in
/-- **The cohomology at a point is read on the local ring.**  Let `a : U ⟶ Y` be étale, `u` a point
of the scheme `U` with image `y`, and `h` the flat morphism
$\operatorname{Spec}(\mathcal{O}_{U,u}) \to Y$.  For `K` with quasi-coherent cohomology the degrees
of nonzero cohomology of `K` at `y` are those of $\mathbf{L}h^*K$. -/
theorem mem_cohomologyDegrees_iff_pull_fromSpecStalkHom {K : D B S hS Y} (hK : Dqc Y K) (i : ℤ) :
    i ∈ cohomologyDegrees K y ↔ ¬ IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS _ _) i).obj ((pull (fromSpecStalkHom a u)).obj K)) := by
  rw [← ptsMap_fromSpecStalkHom_closedPoint hu,
    ← cohomologyDegrees_pull_of_isFlat _ (isFlatHom_fromSpecStalkHom ha) hK]
  exact mem_cohomologyDegrees_iff_of_forall_specializes (T := BigFppfOver.specStalk B S hS U u)
    (m := IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u))
    (inferInstanceAs (IsAffine (Spec _))) (fun t ↦ IsLocalRing.specializes_closedPoint t)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hK) i

include ha hu in
/-- Let `a : U ⟶ Y` be étale, `u` a point of the scheme `U` with image `y`, and `h` the flat
morphism $\operatorname{Spec}(\mathcal{O}_{U,u}) \to Y$.  For `K` with quasi-coherent cohomology the
point `y` is in the support of `K` if and only if $\mathbf{L}h^*K \neq 0$, and
$\operatorname{sup}_y(K) = \operatorname{sup}(\mathbf{L}h^*K)$. -/
theorem mem_supp_iff_and_supAt_eq_sup_pull_fromSpecStalkHom {K : D B S hS Y} (hK : Dqc Y K) :
    (y ∈ supp Y K ↔ ¬ IsZero ((pull (fromSpecStalkHom a u)).obj K)) ∧
      supAt K y = ((pull (fromSpecStalkHom a u)).obj K).sup := by
  have h := mem_cohomologyDegrees_iff_pull_fromSpecStalkHom ha hu hK
  refine ⟨?_, congrArg sSup (Set.ext h)⟩
  rw [mem_supp_iff_nonempty_cohomologyDegrees]
  refine ⟨fun ⟨i, hi⟩ h₀ ↦ (h i).1 hi (Functor.map_isZero _ h₀), fun h₀ ↦ ?_⟩
  obtain ⟨i, hi⟩ := DerivedCategory.exists_not_isZero_homology h₀
  exact ⟨i, (h i).2 hi⟩

end DCAG.AlgebraicSpace
