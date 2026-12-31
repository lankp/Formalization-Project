/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.Tags.Attribute
import Preliminaries.CommutativeAlgebra.Henselian.CompletionStrictHenselization
import Preliminaries.MoreOnAlgebra.GRing.Henselization

/-!
# Regularity of completions and strict henselizations

Let `S` be a Noetherian local G-ring, for example an excellent local ring.  The homomorphisms from
`S` to its completion $\widehat{S}$ and to the completion of the strict henselization of
$\widehat{S}$ are regular local homomorphisms to excellent local rings.

## Main results

* `IsLocalRing.IsHenselization.isRegularRingHom`: the homomorphism from a Noetherian local ring to
  a henselization of it, for instance the strict one, is regular.
* `IsGRing.isRegularRingHom_adicCompletion`: the completion of `S`.
* `IsGRing.isRegularRingHom_adicCompletion_strictHenselization`: the completion of the strict
  henselization of the completion of `S`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.33 (3).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04GU, 07EP, 07GH, 07QI, 07QR, 07QT and
  07QW.

## Tags

G-ring, excellent ring, completion, strict henselization, regular homomorphism
-/

public section

open CategoryTheory IsLocalRing

universe u

/-- The homomorphism from a Noetherian local ring `R` to its henselization `A` with respect to an
extension `K` of the residue field, for instance the strict henselization, is regular:
`A` is a Noetherian ring and a filtered colimit of étale `R`-algebras.  By AxiomMath's
`RingHom.isRegular_of_filteredColimit_smooth` ([Stacks, Tag 07EP]). -/
theorem IsLocalRing.IsHenselization.isRegularRingHom {R A : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [Algebra R A] (K : Type u) [Field K]
    [Algebra (ResidueField R) K] [IsHenselization R K A] :
    RingHom.IsRegular (algebraMap R A) := by
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization (A := R) K
  obtain ⟨J, _, _, pres, hpres⟩ :=
    ind_etale_of_universe_le.{u, u, u} (R := R) K (Rh := A)
  obtain ⟨ι, _, _, _, F, _⟩ := IsFiltered.exists_directed J
  let pres' := pres.reindex F
  exact RingHom.isRegular_of_filteredColimit_smooth pres'.diag pres'.cocone pres'.isColimit
    (fun i ↦ by
      have : Algebra.Etale R (pres'.diag.obj i) := hpres (F.obj i)
      infer_instance)
    fun p _ ↦ p.isNoetherianRing_fiber A

namespace IsGRing

/-- The fibre rings of a homomorphism to a Noetherian ring are Noetherian. -/
private theorem isNoetherianRing_fiber_toAlgebra {R B : Type*} [CommRing R] [CommRing B]
    [IsNoetherianRing B] (f : R →+* B) (p : Ideal R) [p.IsPrime] :
    letI := f.toAlgebra
    IsNoetherianRing (p.Fiber B) :=
  letI := f.toAlgebra
  p.isNoetherianRing_fiber B

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- **Lemma 9.33 (3)** (`lem:regular-klt-cases`), the completion: for a Noetherian local G-ring `S`,
the homomorphism $S \to \widehat{S}$ is a regular local homomorphism to an excellent local ring.

Source statement: "Let $(S,\mathfrak{m},k)$ be an excellent local $\mathbb{Q}$-algebra with a
dualizing complex $\omega^\bullet_S$. [...] The homomorphisms $S \to \widehat{S}$ and [...] are
regular local homomorphisms to excellent Noetherian local rings".

An excellent ring is a G-ring by definition, and it is Noetherian.  Neither the dualizing complex
nor the assumption that `S` contains $\mathbb{Q}$ is used. -/
@[paper Lan26m "lem:regular-klt-cases" "(completion)"]
theorem isRegularRingHom_adicCompletion (hS : IsGRing S) :
    RingHom.IsRegular (algebraMap S (AdicCompletion (maximalIdeal S) S)) ∧
      IsLocalHom (algebraMap S (AdicCompletion (maximalIdeal S) S)) ∧
      IsExcellent (AdicCompletion (maximalIdeal S) S) :=
  ⟨isRegularRingHom_algebraMap_adicCompletion hS _, inferInstance,
    isExcellent_of_standard_classes_and_finiteType.{u, u}.2.1 _⟩

/-- **Lemma 9.33 (3)** (`lem:regular-klt-cases`), the completion of the strict henselization: let
`S` be a Noetherian local G-ring and `A` a strict henselization of its completion $\widehat{S}$.
Then the homomorphism $S \to \widehat{A}$ is a regular local homomorphism to an excellent local
ring.

Source statement: "Let $(S,\mathfrak{m},k)$ be an excellent local $\mathbb{Q}$-algebra with a
dualizing complex $\omega^\bullet_S$. [...] The homomorphisms [...] and $S \to
\widehat{(\widehat{S})^{\textrm{sh}}}$ are regular local homomorphisms to excellent Noetherian local
rings".

An excellent ring is a G-ring by definition, and it is Noetherian.  Neither the dualizing complex
nor the assumption that `S` contains $\mathbb{Q}$ is used.  That `A` is a filtered
colimit of étale algebras over $\widehat{S}$ is part of AxiomMath's definition of a strict
henselization, over every local ring. -/
@[paper Lan26m "lem:regular-klt-cases" "(strict henselization)"]
theorem isRegularRingHom_adicCompletion_strictHenselization (hS : IsGRing S) {A : Type u}
    [CommRing A] [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal S) S) A] (K : Type u)
    [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal S) S)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal S) S)) K]
    [IsHenselization (AdicCompletion (maximalIdeal S) S) K A] :
    let f := ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
      (algebraMap (AdicCompletion (maximalIdeal S) S) A)).comp
        (algebraMap S (AdicCompletion (maximalIdeal S) S))
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A), RingHom.IsRegular f ∧ IsLocalHom f ∧
      IsExcellent (AdicCompletion (maximalIdeal A) A) := by
  intro f
  obtain ⟨hreg, hloc, hexc⟩ := isRegularRingHom_adicCompletion hS
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization
    (A := AdicCompletion (maximalIdeal S) S) K
  obtain ⟨Rh, _, _, _, _⟩ := exists_isHenselization_residueField (AdicCompletion (maximalIdeal S) S)
  have hA : IsGRing A := (isGRing_henselization_and_strictHenselization
    (AdicCompletion (maximalIdeal S) S) Rh A K hexc.1.2.1).2
  have : IsLocalHom (algebraMap (AdicCompletion (maximalIdeal S) S) A) :=
    IsHenselization.isLocalHom (L := K)
  refine ⟨inferInstance, RingHom.IsRegular.comp _ _ hreg (RingHom.IsRegular.comp _ _
    (IsHenselization.isRegularRingHom K) (isRegularRingHom_algebraMap_adicCompletion hA _)
      fun p _ ↦ isNoetherianRing_fiber_toAlgebra _ p)
        fun p _ ↦ isNoetherianRing_fiber_toAlgebra _ p,
    inferInstance, isExcellent_of_standard_classes_and_finiteType.{u, u}.2.1 _⟩

end IsGRing
