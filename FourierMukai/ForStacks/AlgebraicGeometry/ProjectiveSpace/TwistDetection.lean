/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.GlobalSectionsOverField.HomUnit
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeAmple.TwistedPushforward
public import StacksFrontier.AlgebraicGeometry.Perfect.BeilinsonTwistProbes
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic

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

open CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.BeilinsonCoherentCharacterization
open Stacks.AlgebraicGeometry.ProjTwistTensorPow
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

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
  have hL := (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple p
    (projectiveSpaceTwistingSheaf n (Spec (.of k)))).2
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n (Spec (.of k)))
  obtain ⟨⟨⟨a, ha⟩, hb⟩, hc⟩ := hN
  obtain ⟨l₀, hl₀⟩ := exists_isZero_homology_twistedPushforward_iff p
    (projectiveSpaceTwistingSheaf n (Spec (.of k))) hL N ⟨hb, hc⟩ a
  refine ⟨l₀, fun l hl i h ↦ ?_⟩
  rcases lt_or_ge i a with hi | hi
  · exact ha i hi
  refine (hl₀ l hl i hi).1 ?_
  let K := (tensorTwist k n l).obj N
  let e : (dpush p).obj K ≅
      twistedPushforward p (projectiveSpaceTwistingSheaf n (Spec (.of k))) l N :=
    (dpush p).mapIso (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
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
