/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BeilinsonTwistProbes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeAmple.TwistedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.Varieties.GlobalSectionsOverField

/-!
# The negative twists detect the cohomology sheaves of a complex on projective space

Let `k` be a field and `N` in `D^b_coh(ℙⁿ_k)`. For all large `l` and all `i`, the vanishing of
`Hom(𝒪(-l), N[i])` implies `H^i(N) = 0`.

## Main results

* `AlgebraicGeometry.exists_isZero_homology_of_subsingleton_hom_twist`: the statement above.

## References

* [Bal09, Lemma 6.5]
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization
open DCAG.AlgebraicGeometry.ProjTwistTensorPow
open DCAG.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (k : Type u) [Field k] (n : ℕ)

/-- Let `N` be in `D^b_coh(ℙⁿ_k)`. There is an `l₀` such that, for all `l ≥ l₀` and all `i`,
`Hom(𝒪(-l), N[i]) = 0` implies `H^i(N) = 0`. -/
theorem exists_isZero_homology_of_subsingleton_hom_twist
    (N : DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules)
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun M : (projectiveSpaceOverRing n (CommRingCat.of k)).Modules ↦ M.IsCoherent) N) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ i : ℤ, Subsingleton (twistSingle k n (-(l : ℤ)) ⟶ N⟦i⟧) →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj N) := by
  let P := projectiveSpaceOver n (Spec (.of k))
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  have hp : IsProper p := inferInstance
  have hL := (DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple p
    (projectiveSpaceTwistingSheaf n (Spec (.of k)))).2
      (DCAG.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n (Spec (.of k)))
  obtain ⟨⟨⟨a, ha⟩, hb⟩, hc⟩ := hN
  obtain ⟨l₀, hl₀⟩ := exists_isZero_homology_twistedPushforward_iff p
    (projectiveSpaceTwistingSheaf n (Spec (.of k))) hL N ⟨hb, hc⟩ a
  refine ⟨l₀, fun l hl i h ↦ ?_⟩
  rcases lt_or_ge i a with hi | hi
  · exact ha i hi
  refine (hl₀ l hl i hi).1 ?_
  let K := (tensorTwist k n l).obj N
  let e : (derivedPushforward p).obj K ≅
      twistedPushforward p (projectiveSpaceTwistingSheaf n (Spec (.of k))) l N :=
    (derivedPushforward p).mapIso (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      P.toRingedSpace.sheaf).obj N).mapIso ((DerivedCategory.singleFunctor P.Modules 0).mapIso
        (tensorPowModuleProjectiveTwistIso n (Spec (.of k)) l).symm)) ≪≫
      (twistedPushforwardIso p _ l N).symm
  have e' := (DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).mapIso e
  refine IsZero.of_iso ?_ e'.symm
  refine isZero_homology_derivedPushforward_of_subsingleton_hom p K i ?_ ?_
  · exact (SheafOfModules.isQuasicoherent (Spec (.of k)).ringCatSheaf).prop_of_iso e'.symm
      (isQuasicoherent_homology_twistedPushforward p _ l N hc i)
  · exact ((twistProbe k n l).read N i).subsingleton_congr.1 h

end AlgebraicGeometry
