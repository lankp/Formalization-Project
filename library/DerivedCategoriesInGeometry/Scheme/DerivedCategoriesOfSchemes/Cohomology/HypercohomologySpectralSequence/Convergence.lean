/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/HypercohomologySpectralSequence/Convergence.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEIsoOfCohomologyIsomorphisms
public import Preliminaries.DerivedCategories.Duality.KoszulGeneration.TruncationCriterion
public import Preliminaries.DerivedCategories.Functor
public import SchemeTheory.CohomologyOfSchemes.HypercohomologySpectralSequence.DerivedGlobalSections

/-!
# Boundedness and convergence of the hypercohomology spectral sequence

Let `X` be a quasi-compact quasi-separated scheme and let `K` be an object of `D_QCoh(𝒪_X)`. The
spectral sequence

```

E_2^{i, j} = H^i(X, H^j(K)) ⟹ H^{i + j}(X, K)

```

of the canonical truncations of `K` is bounded and converges to the hypercohomology of `K`. The
cohomology of quasi-coherent modules vanishes from some degree `N` on, so the second page lives in
the strip `0 ≤ i < N`.

## Main results

* `AlgebraicGeometry.hypercohomologySpectralSequence_abutsTo`: it converges to the hypercohomology
  of the object.
* `AlgebraicGeometry.isZero_hypercohomologySpectralSequence_page_two`: its second page vanishes
  outside the band of columns `0 ≤ p < N`, in every row.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 0BKK](https://stacks.math.columbia.edu/tag/0BKK)
* [Stacks Project, Tag 0G9Q](https://stacks.math.columbia.edu/tag/0G9Q)
* [Stacks Project, Tag 0GA1](https://stacks.math.columbia.edu/tag/0GA1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence Opposite
open TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.FilteredComplex

universe u

-- `library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, reached through the
-- import of
-- [Stacks, Tag 08D4], supplies a second `HasDerivedCategory` instance for module sheaves, with a
-- smaller hom universe. The derived global-sections functor of the canonical truncation spectral
-- sequence is built with the standard one, so the standard one is given priority here; without
-- that the two readings of `DerivedCategory (SheafOfModules 𝒪_X)` differ by a universe.
attribute [local instance 2000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The cohomology sheaves of a canonical truncation of a complex with quasi-coherent cohomology
are quasi-coherent: below the truncation degree they are those of the complex, above it they
vanish. -/
theorem isQuasicoherent_homology_Q_truncLE
    (L : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
    (hL : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
        (DerivedCategory.Q.obj L)).IsQuasicoherent) (a j : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
      (DerivedCategory.Q.obj (L.truncLE a))).IsQuasicoherent := by
  by_cases hj : j ≤ a
  · have := DerivedCategory.isIso_homologyFunctor_map_Q_map_ιTruncLE L a j hj
    exact (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).map
          (DerivedCategory.Q.map (L.ιTruncLE a)))).symm (hL j)
  · exact isQuasicoherent_of_isZero X _
      (DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj (L.truncLE a)) a j (by lia))

variable (L : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
  (T : CanonicalTruncationSpectralSequence X.toRingedSpace L)

/-- The inclusion of the canonical truncation `τ_{≤ n}` induces an isomorphism on hypercohomology in
the degrees `≤ n`. This is [Stacks, Tag 08D4] (1) for a complex. -/
theorem isIso_homology_RΓ_map_Q_ιTruncLE
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
    (hM : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
        (DerivedCategory.Q.obj M)).IsQuasicoherent)
    (a n : ℤ) (hn : n ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{u}
        ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n).map
      (T.RΓ.map (DerivedCategory.Q.map (M.ιTruncLE a)))) := by
  have htrunc : IsIso ((DerivedCategory.TStructure.t.truncLE a).map
      (DerivedCategory.Q.map (M.ιTruncLE a))) :=
    (DCAG.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap
      (DerivedCategory.Q.map (M.ιTruncLE a)) a).2 fun j hj ↦
        DerivedCategory.isIso_homologyFunctor_map_Q_map_ιTruncLE M a j hj
  have h₁ := isIso_homology_RΓ_map_truncLEι X L T (DerivedCategory.Q.obj (M.truncLE a))
    (isQuasicoherent_homology_Q_truncLE X M hM a) a n hn
  have h₂ := isIso_homology_RΓ_map_truncLEι X L T (DerivedCategory.Q.obj M) hM a n hn
  have hnat : (DerivedCategory.TStructure.t.truncLE a).map
        (DerivedCategory.Q.map (M.ιTruncLE a)) ≫
      (DerivedCategory.TStructure.t.truncLEι a).app (DerivedCategory.Q.obj M) =
        (DerivedCategory.TStructure.t.truncLEι a).app (DerivedCategory.Q.obj (M.truncLE a)) ≫
          DerivedCategory.Q.map (M.ιTruncLE a) := by
    simpa only [Functor.id_map] using
      (DerivedCategory.TStructure.t.truncLEι a).naturality (DerivedCategory.Q.map (M.ιTruncLE a))
  let F := T.RΓ ⋙ DerivedCategory.homologyFunctor
    (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n
  have h₃ : IsIso (F.map ((DerivedCategory.TStructure.t.truncLE a).map
      (DerivedCategory.Q.map (M.ιTruncLE a)))) := inferInstance
  have hcomp : IsIso (F.map ((DerivedCategory.TStructure.t.truncLEι a).app
      (DerivedCategory.Q.obj (M.truncLE a)) ≫ DerivedCategory.Q.map (M.ιTruncLE a))) := by
    rw [← hnat, F.map_comp]
    exact IsIso.comp_isIso' h₃ h₂
  rw [F.map_comp] at hcomp
  exact IsIso.of_isIso_comp_left (F.map ((DerivedCategory.TStructure.t.truncLEι a).app
    (DerivedCategory.Q.obj (M.truncLE a)))) (F.map (DerivedCategory.Q.map (M.ιTruncLE a)))

variable (K : QuasicoherentDerivedCategory X)
  (S : HypercohomologySpectralSequence X.toRingedSpace K.obj)

/-- The chosen representative of an object with quasi-coherent cohomology has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_representative (j : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
      (DerivedCategory.Q.obj S.representative)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).mapIso S.representativeIso.symm)
    (K.property j)

/-- The hypercohomology of a high filtration step vanishes in a fixed total degree. The `p`-th step
is `τ_{≤ -p}` of the representative, so it lies in degrees `≤ -p`, and as the cohomology of
quasi-coherent modules vanishes from degree `N` on, its hypercohomology lies in degrees
`≤ -p + N - 1` ([Stacks, Tag 08D4]). -/
theorem exists_isZero_hypercohomology_filtration_obj (N : ℕ)
    (hN : ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M))
    (n : ℤ) :
    ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero (hypercohomology X.toRingedSpace S.truncation.RΓ
        (S.truncation.filtered.filtration.obj (op p)) n) := by
  refine ⟨(N : ℤ) - n, fun p hp ↦ ?_⟩
  have hrep := isQuasicoherent_homology_representative X K S
  have hle : (DerivedCategory.Q.obj (S.representative.truncLE (-p))).IsLE (-p) := inferInstance
  have hz := isZero_hypercohomology_of_isLE X S.representative S.truncation N hN
    (DerivedCategory.Q.obj (S.representative.truncLE (-p)))
    (isQuasicoherent_homology_Q_truncLE X S.representative hrep (-p)) (-p) n hle (by lia)
  exact hz.of_iso ((DerivedCategory.homologyFunctor
    (ModuleCat.{u}
      ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n).mapIso
      (S.truncation.RΓ.mapIso (DerivedCategory.Q.mapIso (S.truncation.stepIso p))))

/-- The inclusion of a low filtration step is an isomorphism on hypercohomology in a fixed total
degree. The `p`-th step is `τ_{≤ -p}` of the representative, and for `p ≤ -n` the degree `n` is one
the truncation retains. -/
theorem exists_isIso_hypercohomologyMap_filtration_ι (n : ℤ) :
    ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (hypercohomologyMap X.toRingedSpace S.truncation.RΓ
        (S.truncation.filtered.filtration.ι.app (op p)) n) := by
  refine ⟨-n, fun p hp ↦ ?_⟩
  have hg := isIso_homology_RΓ_map_Q_ιTruncLE X S.representative S.truncation S.representative
    (isQuasicoherent_homology_representative X K S) (-p) n (by lia)
  let F := S.truncation.RΓ ⋙ DerivedCategory.homologyFunctor
    (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n
  replace hg : IsIso (F.map _) := hg
  have hcomp : IsIso (F.map (DerivedCategory.Q.map (S.truncation.filtered.filtration.ι.app (op p)) ≫
      DerivedCategory.Q.map S.truncation.underlyingIso.hom)) := by
    rw [← Functor.map_comp, ← S.truncation.stepIso_hom_comp p, Functor.map_comp, F.map_comp]
    infer_instance
  rw [F.map_comp] at hcomp
  exact IsIso.of_isIso_comp_right
    (F.map (DerivedCategory.Q.map (S.truncation.filtered.filtration.ι.app (op p))))
    (F.map (DerivedCategory.Q.map S.truncation.underlyingIso.hom))

/-- A quasi-coherent module in degree zero has hypercohomology only in the degrees `0, …, N - 1`. -/
theorem isZero_hypercohomology_single (N : ℕ)
    (hN : ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M))
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (hM : M.IsQuasicoherent) (n : ℤ)
    (hn : n < 0 ∨ (N : ℤ) ≤ n) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u}
        ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n).obj
      (T.RΓ.obj ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M))) := by
  have hGE : ((DerivedCategory.singleFunctor
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M).IsGE 0 := inferInstance
  have hLE : ((DerivedCategory.singleFunctor
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M).IsLE 0 := inferInstance
  have hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M)).IsQuasicoherent := by
    intro j
    by_cases hj : j = 0
    · subst hj
      exact (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).app M).symm hM
    · refine isQuasicoherent_of_isZero X _ ?_
      rcases lt_or_gt_of_ne hj with hj' | hj'
      · exact ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M).isZero_of_isGE 0 j hj'
      · exact ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M).isZero_of_isLE 0 j hj'
  rcases hn with hn | hn
  · exact isZero_hypercohomology_of_isGE X L T _ hcoh 0 n hGE hn
  · exact isZero_hypercohomology_of_isLE X L T N hN _ hcoh 0 n hLE (by lia)

/-- The second page of the hypercohomology spectral sequence vanishes outside the columns
`0 ≤ p < N`, where `N` is a bound for the cohomology of quasi-coherent modules on `X`. -/
theorem isZero_hypercohomologySpectralSequence_page_two (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (K : QuasicoherentDerivedCategory X) (N : ℕ)
    (hN : ∀ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)), M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero (((groupSections X).rightDerivedPlus p).obj M))
    (p j : ℤ) (hp : p < 0 ∨ (N : ℤ) ≤ p) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace K.obj).spectralSequence.page 2).X
      (p, j)) := by
  obtain ⟨e₂⟩ := hypercohomologySpectralSequence_e₂ X.toRingedSpace K.obj p j
  exact e₂.isZero_iff.mpr
    (isZero_hypercohomology_single X
      (hypercohomologySpectralSequence X.toRingedSpace K.obj).representative
      (hypercohomologySpectralSequence X.toRingedSpace K.obj).truncation N hN
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj K.obj) (K.property j)
      p hp)

/-- The hypercohomology spectral sequence of an object `K` of `D_QCoh(𝒪_X)` on a quasi-compact
quasi-separated scheme converges to the hypercohomology of `K`: each `H^n(X, K)` has a finite
decreasing filtration whose graded pieces are the terms of the infinity page. -/
@[stacks 0G9Q "convergence"]
theorem hypercohomologySpectralSequence_abutsTo (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (K : QuasicoherentDerivedCategory X) :
    (hypercohomologySpectralSequence X.toRingedSpace K.obj).spectralSequence.AbutsTo
      (fun n ↦ (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj
          (op (⊤ : Opens X.carrier)))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace K.obj).truncation.RΓ.obj K.obj)) := by
  obtain ⟨N, hN⟩ := exists_isZero_rightDerivedPlus_groupSections X
  set S := hypercohomologySpectralSequence X.toRingedSpace K.obj with hS
  obtain ⟨-, F, hF, -, hfinite, hInf, hgraded⟩ := S.truncation.convergence
    (fun n ↦ exists_isZero_hypercohomology_filtration_obj X K S N hN n)
    (fun n ↦ exists_isIso_hypercohomologyMap_filtration_ι X K S n)
  have hAbuts : S.truncation.spectralSequence.AbutsTo
      (fun n ↦ hypercohomology X.toRingedSpace S.truncation.RΓ S.truncation.filtered.X n) :=
    ⟨hInf, F, hF, hfinite, hgraded⟩
  exact ((hAbuts.of_iso fun n ↦ (DerivedCategory.homologyFunctor
    (ModuleCat.{u}
      ((structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : Opens X.carrier)))) n).mapIso
      (S.truncation.RΓ.mapIso (DerivedCategory.Q.mapIso S.truncation.underlyingIso ≪≫
        S.representativeIso))).shiftStart (by lia)).truncationRenumber

end AlgebraicGeometry
