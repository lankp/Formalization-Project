/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.ProjectiveResolutionOfQuasiIso
public import FourierMukai.ForStacks.Homology.HomComplex.Single
public import StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.KProjective
public import StacksFrontier.Homology.Perfect.BettiConstructible
public import StacksFrontier.Homology.Perfect.FreeComplexLength
public import StacksFrontier.Homology.Perfect.MinimalChainModel
public import StacksFrontier.Homology.Perfect.MinimalRepresentative.LocalRing
public import StacksFrontier.Homology.PseudoCoherent.Coherent

/-!
# Minimal free resolutions over a Noetherian local ring

Let $R$ be a Noetherian local ring with maximal ideal $\mathfrak m$ and residue field $k$, and $M$
a finite $R$-module.  Then $M$ has a minimal free resolution: a resolution $P \to M$ by finite free
modules whose differentials have image in $\mathfrak m P$.

## Main results

* `IsLocalRing.range_d_le_smul_top_of_finrank_eq`: a bounded above complex $P$ of finite free
  modules over a local ring whose terms have the ranks $\dim_k H^i(P \otimes^{\mathbf L}_R k)$ has
  differentials with image in $\mathfrak m P$.
* `IsLocalRing.exists_projectiveResolution_range_d_le_smul_top`: a finite module over a Noetherian
  local ring has a minimal free resolution.

## Implementation notes

The resolution is the rank-minimal representative of AxiomMath's
`StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing` ([Stacks, Tag 0BCC])
for the object $M[0]$ of the derived category, which is pseudo-coherent by
`Dualizing.isPseudoCoherent_singleFunctor_obj` ([Stacks, Tag 066E]).
Its terms $P^i$ are free of rank $\dim_k H^i(M \otimes^{\mathbf L}_R k)$.
As $P \otimes_R k$ computes $M \otimes^{\mathbf L}_R k$, the homology of $P \otimes_R k$ has the
dimensions of its terms, so its differentials vanish: this is the minimality.  The terms in
positive degrees vanish because derived extension of scalars preserves upper cohomological bounds.
The complex is read as a projective resolution with
`CochainComplex.projectiveResolutionOfQuasiIso`.

## References

* [Stacks, Tags 0BCC, 066E]
* [Lan26l], Lemma 3.1

## Tags

minimal free resolution, local ring, Betti number
-/

public section

universe u

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

namespace IsLocalRing

open StacksDraft CochainComplex.DerivedExtensionScalars

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Let `P` be a bounded above complex of finite free modules over a local ring `R` with residue
field $k$, representing an object `K` of the derived category.  If the rank of $P^i$ is
$\dim_k H^i(K \otimes^{\mathbf L}_R k)$ for every $i$, then the differentials of `P` have image in
$\mathfrak m P$: the complex $P \otimes_R k$ computes $K \otimes^{\mathbf L}_R k$, so its homology
has the dimensions of its terms and its differentials vanish.

The proof rests on AxiomMath's `StacksDraft.Perfect.d_eq_zero_of_finrank_homology_eq`,
`LinearMap.range_le_smul_top_of_extendScalars_map_eq_zero`,
`StacksDraft.Perfect.finite_extendScalars` and `StacksDraft.Perfect.finrank_extendScalars`. -/
theorem range_d_le_smul_top_of_finrank_eq
    (D : TotalDerivedExtensionScalars.{u, u, u} (residue R))
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ i, Module.Free R (P.X i)] [∀ i, Module.Finite R (P.X i)]
    {K : DerivedCategory (ModuleCat.{u} R)} (e : DerivedCategory.Q.obj P ≅ K)
    (h : ∀ i, Module.finrank R (P.X i) = Module.finrank (ResidueField R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (ResidueField R)) i).obj
        (D.functor.obj K))) (i j : ℤ) :
    LinearMap.range (P.d i j).hom ≤ maximalIdeal R • (⊤ : Submodule R (P.X j)) := by
  let red := ModuleCat.extendScalars.{u, u, u} (residue R)
  let E := (red.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have (i : ℤ) : Projective (P.X i) := ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
  have := D.comparison_isIso_of_projective P b
  let c := asIso (D.comparison.app P)
  let eH : E.homology i ≅ (DerivedCategory.homologyFunctor _ i).obj (D.functor.obj K) :=
    ((DerivedCategory.homologyFunctorFactors _ i).app E).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso (c.symm ≪≫ D.functor.mapIso e)
  have : Module.Finite (ResidueField R) (E.X i) :=
    Perfect.finite_extendScalars (residue R) (P.X i) inferInstance
  have hE : Module.finrank (ResidueField R) (E.homology i) =
      Module.finrank (ResidueField R) (E.X i) := by
    rw [eH.toLinearEquiv.finrank_eq, ← h i]
    exact (Perfect.finrank_extendScalars (residue R) (P.X i) inferInstance).symm
  by_cases hij : i + 1 = j
  · exact LinearMap.range_le_smul_top_of_extendScalars_map_eq_zero (P.d i j) (maximalIdeal R)
      (Perfect.d_eq_zero_of_finrank_homology_eq E i j hij hE)
  · rw [P.shape i j hij, ModuleCat.hom_zero, LinearMap.range_zero]
    exact bot_le

variable (R) in
/-- A finite module `M` over a Noetherian local ring `R`, as an object of the derived category in
degree `0`, is represented by a complex of finite free modules in degrees $\le 0$ whose
differentials have image in $\mathfrak m P$.

The complex is the one of `StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing`
([Stacks, Tag 0BCC]); `M` is pseudo-coherent by
`Dualizing.isPseudoCoherent_singleFunctor_obj` ([Stacks, Tag 066E]). -/
theorem exists_cochainComplex_range_d_le_smul_top [IsNoetherianRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ, P.IsStrictlyLE 0 ∧
      (∀ i, Module.Free R (P.X i)) ∧ (∀ i, Module.Finite R (P.X i)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅
        (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R M)) ∧
      ∀ i j, LinearMap.range (P.d i j).hom ≤
        maximalIdeal R • (⊤ : Submodule R (P.X j)) := by
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)
  let D := totalDerivedExtensionScalars.{u, u, u} (residue R)
  obtain ⟨-, b, -, P, hPb, ⟨hPX, ⟨e⟩⟩, -⟩ :=
    Perfect.exists_unique_boundedAbove_free_complex_representing.{u, u} K
      (Dualizing.isPseudoCoherent_singleFunctor_obj (ModuleCat.of R M))
  have hfree (i : ℤ) : Module.Free R (P.X i) := by
    obtain ⟨ei⟩ := hPX i
    exact Module.Free.of_equiv ei.toLinearEquiv.symm
  have hfin (i : ℤ) : Module.Finite R (P.X i) := by
    obtain ⟨ei⟩ := hPX i
    exact Module.Finite.equiv ei.toLinearEquiv.symm
  have hrank (i : ℤ) : Module.finrank R (P.X i) = Module.finrank (ResidueField R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (ResidueField R)) i).obj
        (D.functor.obj K)) := by
    obtain ⟨ei⟩ := hPX i
    rw [ei.toLinearEquiv.finrank_eq, finrank_ulift, Module.finrank_fin_fun]
  refine ⟨P, (CochainComplex.isStrictlyLE_iff P 0).2 fun i hi ↦ ?_, hfree, hfin, ⟨e⟩,
    range_d_le_smul_top_of_finrank_eq D P b e hrank⟩
  have := D.maps_t_le K 0
  have := ModuleCat.subsingleton_of_isZero
    (DerivedCategory.isZero_of_isLE (D.functor.obj K) 0 i hi)
  exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_eq_zero_iff_of_free R _).1
    ((hrank i).trans Module.finrank_zero_of_subsingleton))

variable (R) in
/-- **Existence of minimal free resolutions.**  A finite module `M` over a Noetherian local ring
`R` has a resolution `P` by finite free modules whose differentials have image in
$\mathfrak m P$.

The resolution is the complex of
`StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing` ([Stacks, Tag 0BCC])
representing `M` in degree `0`. -/
theorem exists_projectiveResolution_range_d_le_smul_top [IsNoetherianRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ P : ProjectiveResolution (ModuleCat.of R M),
      (∀ n, Module.Free R (P.complex.X n)) ∧ (∀ n, Module.Finite R (P.complex.X n)) ∧
      ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
        maximalIdeal R • (⊤ : Submodule R (P.complex.X n)) := by
  obtain ⟨P, hP, hfree, hfin, ⟨e⟩, hmin⟩ := exists_cochainComplex_range_d_le_smul_top R M
  have (i : ℤ) : Projective (P.X i) := ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
  have := CochainComplex.isKProjective_of_projective P 0
  obtain ⟨f, hf⟩ := CochainComplex.IsKProjective.Q_map_surjective P _
    (e.hom ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app _)
  have : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := f)).1 (hf ▸ inferInstance)
  exact ⟨P.projectiveResolutionOfQuasiIso f, fun _ ↦ hfree _, fun _ ↦ hfin _,
    fun _ ↦ hmin _ _⟩

end IsLocalRing
