/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Charts
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HomDimensionBound
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperHom
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.CompleteIntersection.DualNumberBetti

/-!
# Example: the skyscraper sheaf of the point of the spectrum of the dual numbers

For a field $k$, the statements of [Lan26l, §2.5, §2.6 and Lemma 3.1] (`lem:skyscraper`) for the
scheme $\operatorname{Spec}(k[\varepsilon])$, $k[\varepsilon] = k[x]/(x^2)$, and the skyscraper
sheaf $S$ of its point: $\operatorname{Hom}(S, S[n]) \ne 0$ and $\mathcal{E}xt^n(S, S) \ne 0$ for
every $n \ge 0$.

## Main results

* `DCAG.CompleteIntersection.DualNumber.isArtinianRing`: the ring $k[\varepsilon]$ is
  Artinian.
* `DCAG.CompleteIntersection.DualNumber.topologicalKrullDim_spec_le`: the scheme
  $\operatorname{Spec}(k[\varepsilon])$ has Krull dimension at most $0$.
* `DCAG.CompleteIntersection.DualNumber.isClosed_singleton_spec`: the point of
  $\operatorname{Spec}(k[\varepsilon])$ is closed.
* `DCAG.CompleteIntersection.DualNumber.finrank_hom`: [Lan26l, Lemma 3.1]
  (`lem:skyscraper`) for the point $x$ of $\operatorname{Spec}(k[\varepsilon])$ and its skyscraper
  sheaf $S$: for every $n \ge 0$, the space $\operatorname{Hom}(S, S[n])$ has dimension
  $[\kappa(x) : k] \cdot 1$ over $k$.
* `DCAG.CompleteIntersection.DualNumber.not_isZero_derivedSheafExt`: the bound for the
  dimension of $\operatorname{Hom}(S, S[n])$ from the local-to-global spectral sequence,
  `finrank_hom_shift_le_sum`, for $\operatorname{Spec}(k[\varepsilon])$ and $d = 0$: as
  $\operatorname{Hom}(S, S[n]) \ne 0$, the sheaf $\mathcal{E}xt^n(S, S)$ is not zero for $n \ge
  0$.
* `DCAG.CompleteIntersection.DualNumber.not_isZero_homology_derivedHom`: the display (2.3)
  of [Lan26l, §2.6] for $\operatorname{Spec}(k[\varepsilon])$ as an affine open subscheme of
  itself: with $R = k[\varepsilon]$ and $S_U = R\Gamma(U, S)$, the module
  $H^n(R\operatorname{Hom}_R(S_U, S_U))$ is not zero for $n \ge 0$, as the sheaf associated with
  it is $\mathcal{E}xt^n(S, S)$.

## References

* [Lan26l] §2.5, §2.6 and Lemma 3.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry DualNumber
open DCAG.Examples (dualNumberHom)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection.DualNumber

variable (k : Type u) [Field k]

/-- The ring $k[\varepsilon]$ is Artinian. -/
theorem isArtinianRing : IsArtinianRing k[ε] :=
  have : IsScalarTower k k[ε] k[ε] :=
    ⟨fun a b c ↦ by ext <;> simp [mul_add]⟩
  IsArtinianRing.of_finite k k[ε]

/-- The scheme $\operatorname{Spec}(k[\varepsilon])$ is locally Noetherian. -/
instance instIsLocallyNoetherianSpec : IsLocallyNoetherian (Spec (.of k[ε])) :=
  LocallyOfFiniteType.isLocallyNoetherian (dualNumberHom k)

/-- The scheme $\operatorname{Spec}(k[\varepsilon])$ has Krull dimension at most $0$. -/
theorem topologicalKrullDim_spec_le :
    topologicalKrullDim (Spec (.of k[ε])) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  have := isArtinianRing k
  have : Ring.KrullDimLE 0 k[ε] := inferInstance
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k[ε]).le.trans ?_
  exact (Order.krullDimLE_iff 0 _).1 this

/-- The point of $\operatorname{Spec}(k[\varepsilon])$ is closed. -/
theorem isClosed_singleton_spec (x : Spec (.of k[ε])) : IsClosed ({x} : Set (Spec (.of k[ε]))) := by
  have := isArtinianRing k
  have : DiscreteTopology (Spec (.of k[ε])) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum k[ε]))
  exact isClosed_discrete _

/-- [Lan26l, Lemma 3.1] (`lem:skyscraper`) for the point $x$ of
$\operatorname{Spec}(k[\varepsilon])$ and its skyscraper sheaf $S$: for every $n \ge 0$, the space
$\operatorname{Hom}(S, S[n])$ has dimension $[\kappa(x) : k] \cdot 1$ over $k$. -/
theorem finrank_hom (x : Spec (.of k[ε])) (n : ℕ) :
    letI := modulesLinearOverField k (dualNumberHom k)
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k (dualNumberHom k) x
    Module.finrank k (skyscraperObj _ x ⟶ (skyscraperObj _ x)⟦(n : ℤ)⟧) =
      Module.finrank k ((Spec (.of k[ε])).residueField x) := by
  rw [(finite_and_finrank_hom_skyscraperObj k (dualNumberHom k) x
      (isClosed_singleton_spec k x) n).2,
    bettiNumber_residueField_stalk, mul_one]

/-- The bound for the dimension of $\operatorname{Hom}(S, S[n])$ from the local-to-global spectral
sequence, `finrank_hom_shift_le_sum`, for $\operatorname{Spec}(k[\varepsilon])$ and $d = 0$: as
$\operatorname{Hom}(S, S[n]) \ne 0$, the sheaf $\mathcal{E}xt^n(S, S)$ is not zero for $n \ge 0$. -/
theorem not_isZero_derivedSheafExt (x : Spec (.of k[ε])) (n : ℕ) :
    ¬ Limits.IsZero (DCAG.SheafOfModules.derivedSheafExt (Spec (.of k[ε])).sheaf
      (skyscraperObj _ x) (skyscraperObj _ x) n) := fun h ↦ by
  let := modulesLinearOverField k (dualNumberHom k)
  let := Scheme.residueFieldAlgebraOfStalkStructureMap k (dualNumberHom k) x
  have hx := isClosed_singleton_spec k x
  have hS := derivedCategoryBBounded_isCoherent_skyscraperObj x hx
  have h1 := finrank_hom_shift_le_sum _ _ k (dualNumberHom k) hS hS 0
    (topologicalKrullDim_spec_le k) n
  have : Module.Finite k ((Spec (.of k[ε])).residueField x) :=
    Scheme.finite_residueField_of_isClosed k (dualNumberHom k) x hx
  have h2 : 0 < Module.finrank k ((Spec (.of k[ε])).residueField x) := Module.finrank_pos
  rw [finrank_hom, Finset.sum_range_one, Nat.cast_zero, sub_zero] at h1
  have := ModuleCat.subsingleton_of_isZero
    (isZero_cohomologyOverField_of_isZero k (dualNumberHom k) h 0)
  exact absurd (h1.trans_eq (Module.finrank_zero_of_subsingleton (R := k)
    (M := cohomologyOverField k (dualNumberHom k) (DCAG.SheafOfModules.derivedSheafExt
      (Spec (.of k[ε])).sheaf (skyscraperObj _ x) (skyscraperObj _ x) n) 0))) h2.not_ge

/-- The display (2.3) of [Lan26l, §2.6] for $\operatorname{Spec}(k[\varepsilon])$ as an affine open
subscheme of itself: with $R = k[\varepsilon]$ and $S_U = R\Gamma(U, S)$, the module
$H^n(R\operatorname{Hom}_R(S_U, S_U))$ is not zero for $n \ge 0$, as the sheaf associated with it is
$\mathcal{E}xt^n(S, S)$. -/
theorem not_isZero_homology_derivedHom (x : Spec (.of k[ε])) (n : ℕ) :
    let S := (derivedGlobalSectionsOver (𝟙 (Spec (.of k[ε])))).obj
      ((Scheme.Modules.restrictFunctor (𝟙 (Spec (.of k[ε])))).mapDerivedCategory.obj
        (skyscraperObj _ x))
    ¬ Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k[ε]) n).obj
      ((DCAG.DerivedHom.derivedHomAdjunction (R := k[ε])).hom.obj (Opposite.op S, S))) := by
  intro S h
  have hS := derivedCategoryBBounded_isCoherent_skyscraperObj x (isClosed_singleton_spec k x)
  refine not_isZero_derivedSheafExt k x n ?_
  have h1 := ((tilde.functor (.of k[ε])).map_isZero h).of_iso
    (derivedSheafExtRestrictIsoTilde _ _ hS hS (.of k[ε]) (𝟙 _) n)
  exact h1.of_iso (Scheme.Modules.restrictFunctorId.app _).symm

end DCAG.CompleteIntersection.DualNumber
