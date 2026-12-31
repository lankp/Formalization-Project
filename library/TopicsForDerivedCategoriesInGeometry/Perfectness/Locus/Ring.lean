/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.Basic
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedFibreKernel
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Perfect.Saturation
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat

/-!
# Perfectness near a prime from perfectness after a base change

The argument with derived fibres used here for [Nee23, Lemma 5.14] (the locus where a
pseudo-coherent complex is perfect is open) and in place of the last step of [Nee23, Lemma 5.17]
(points of that locus are detected after a flat base change), at the level of rings.

## Main results

* `fibreCohomologyVanishes_of_isPerfect_baseChange`: let `f : R ⟶ R'` be a ring map, `q'` a
  prime of `R'`, and `K ∈ D(R)` pseudo-coherent with `K ⊗^L_R R'` perfect.  Then the derived
  fibre `K ⊗^L_R κ(q' ∩ R)` has no cohomology below some degree: the fibre
  `(K ⊗^L R') ⊗^L κ(q')` of the perfect complex `K ⊗^L R'` is bounded below (Stacks 066W), it is
  `(K ⊗^L κ(q' ∩ R)) ⊗ κ(q')`, and the field extension `κ(q' ∩ R) ⟶ κ(q')` is faithfully flat
  (AxiomMath's `isZero_homology_totalDerivedExtensionScalars_iff_residueField`).
* `exists_away_isPerfect_of_isPerfect_baseChange`: if moreover `K` is bounded below, there is
  `g ∈ R` outside `q' ∩ R` with `K ⊗^L_R R_g` perfect (Stacks 0BYP).

## Implementation notes

Stacks 0BYP is
`DCAG.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`.
No flatness of `f` is needed.  Boundedness: `K` bounded below is a hypothesis of the second
statement (it is used by Stacks 0BYP); the fibre of a perfect complex is bounded below by
perfectness.  The vanishing `exists_forall_isZero_homology_of_isPerfect` is a private lemma of
AxiomMath's `library/Preliminaries/MoreOnAlgebra/Perfect/Local.lean`, so it is stated here.
Non-vacuity: `DCAG.Examples.exists_away_isPerfect_nonVacuity`.

## References

* [Nee23, Lemmas 5.14 and 5.17].
* Stacks Project, tags 066W, 0BYP.

## Tags

perfect complex, pseudo-coherent, derived base change, derived fibre, localization
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfectness

open DCAG.Perfect

/-- A perfect object of `D(R)` has no cohomology in all sufficiently low degrees (the argument of
AxiomMath's private `exists_forall_isZero_homology_of_isPerfect`). -/
theorem exists_forall_isZero_homology_of_isPerfect {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsPerfect K) :
    ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := hK
  refine ⟨a, fun i hi ↦ ?_⟩
  have hPi : IsZero (P.X i) := P.isZero_of_isStrictlyGE a i hi
  exact (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app P).isZero_iff.mpr
    (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc i) hPi)).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e)

/-- **The derived fibre at `q' ∩ R` is bounded below when the derived base change to `R'` is
perfect** (used in place of the last step of [Nee23, Lemma 5.17]): for a ring map `f : R ⟶ R'`, a
prime `q'` of `R'` and a pseudo-coherent `K ∈ D(R)` with `K ⊗^L_R R'` perfect, there is `a` with
`Hⁱ(K ⊗^L_R κ(q' ∩ R)) = 0` for all `i < a`. -/
theorem fibreCohomologyVanishes_of_isPerfect_baseChange {R R' : Type u} [CommRing R]
    [CommRing R'] (f : R →+* R') (q' : Ideal R') [q'.IsPrime]
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hperf : IsPerfect ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → FibreCohomologyVanishes.{u, u} (q'.comap f) K i := by
  let g' := algebraMap R' q'.ResidueField
  -- the fibre of the perfect complex `K ⊗^L R'` at `q'` is bounded below
  obtain ⟨a, ha⟩ := exists_forall_isZero_homology_of_isPerfect _
    (isPerfect_derivedExtensionScalars.{u, u, u} g' _ hperf)
  let e := (totalDerivedExtensionScalarsComp.{u, u} f g').app K
  -- it is `K ⊗^L κ(q')`, and `R → κ(q')` has kernel `q' ∩ R`
  have hker : RingHom.ker (g'.comp f) = q'.comap f := by
    rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
  exact ⟨a, fun i hi ↦ (fibreCohomologyVanishes_iff_isZero_homology.{u, u} (q'.comap f) K hK i).2
    ((isZero_homology_totalDerivedExtensionScalars_iff_of_ker_eq (Field.toIsField _) _ _ hker K i).1
      ((ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)))⟩

/-- **Perfectness spreads out from a derived base change** ([Nee23, Lemma 5.14 with Lemma 5.17];
Stacks 0BYP): for a ring map `f : R ⟶ R'`, a prime `q'` of `R'` and a pseudo-coherent, bounded below
`K ∈ D(R)` with `K ⊗^L_R R'` perfect, there is `g ∈ R` outside `q' ∩ R` such that `K ⊗^L_R R_g` is
perfect. -/
theorem exists_away_isPerfect_of_isPerfect_baseChange {R R' : Type u} [CommRing R]
    [CommRing R'] (f : R →+* R') (q' : Ideal R') [q'.IsPrime]
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) (hbdd : ∃ c : ℤ, K.IsGE c)
    (hperf : IsPerfect ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :
    ∃ g : R, g ∉ q'.comap f ∧
      IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away g))).functor.obj K) := by
  obtain ⟨a, ha⟩ := fibreCohomologyVanishes_of_isPerfect_baseChange f q' K hK hperf
  obtain ⟨g, hg, hgp, -⟩ :=
    exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u, u} (q'.comap f)
      K hK hbdd a (fun i hi ↦
        (fibreCohomologyVanishes_iff_isZero_homology.{u, u} (q'.comap f) K hK i).1 (ha i hi))
  exact ⟨g, hg, hgp⟩

end DCAG.Perfectness
