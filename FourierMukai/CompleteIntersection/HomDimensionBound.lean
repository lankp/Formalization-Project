/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.LocalToGlobal
public import FourierMukai.ForStacks.AlgebraicGeometry.Cohomology.RightDerivedGlobalSections
public import StacksFrontier.Algebra.Homology.SpectralSequence.AbutsToMap
public import StacksFrontier.Algebra.Homology.SpectralSequence.LengthDegeneration
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.ExtFinitenessUnconditional

/-!
# A bound for the dimension of Hom from the local-to-global spectral sequence

For a proper scheme $X$ over a field $k$ of Krull dimension at most $d$ and $E, F \in
D^b_{\mathrm{coh}}(X)$, the dimension of $\operatorname{Hom}(E, F[n])$ is at most the sum of the
dimensions of $H^p(X, \mathcal{E}xt^{n - p}(E, F))$ for $0 \le p \le d$.

## Main results

* `FourierMukai.CompleteIntersection.length_hom_shift_le_sum`: the bound for lengths, for a
  Noetherian scheme over a field.
* `FourierMukai.CompleteIntersection.finite_hom_shift`: these spaces are finite-dimensional, for a
  proper scheme over a field.
* `FourierMukai.CompleteIntersection.finrank_hom_shift_le_sum`: the bound for dimensions, for a
  proper scheme over a field.

## References

* [Lan26l], §2.6 and the proof of Theorem 5.5 (`thm:global_growth`)
* [Stacks, Tags 0BKM, 0D0D, 02O6]
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Stacks.Cohomology.FilteredComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} (E F : DerivedCategory X.Modules) (k : Type u) [Field k]
  (f : X ⟶ Spec (.of k))

/-- The second page of the local-to-global Ext spectral sequence (`eq:local_to_global`) of a scheme
$f \colon X \to \operatorname{Spec}(k)$ over a field, with its scalars restricted to $k$:
$E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(E, F))$, the cohomology over $k$. -/
theorem nonempty_iso_restrictScalars_page_two_localToGlobal (p : ℕ) (q : ℤ) :
    Nonempty ((ModuleCat.restrictScalars.{u} (Scheme.baseFieldToGlobalFunctions k f)).obj
      (((hypercohomologySpectralSequence X.toRingedSpace
          (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
            F)).spectralSequence.page 2).X (p, q)) ≅
      cohomologyOverField k f (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q) p) := by
  obtain ⟨e⟩ := nonempty_iso_page_two_localToGlobal E F p q
  let T := (hypercohomologySpectralSequence X.toRingedSpace
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation
  exact ⟨(ModuleCat.restrictScalars.{u} (Scheme.baseFieldToGlobalFunctions k f)).mapIso
    (e ≪≫ homologyRightDerivedGlobalSectionsSingleIso X T.RΓ T.α T.isRightDerived p _) ≪≫
      restrictScalarsIsoCohomologyOverField k f _ p⟩

variable
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)
  (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))

include hE hF hd in
/-- Let $X$ be a Noetherian scheme of Krull dimension at most $d$ over a field $k$ and $E, F \in
D^b_{\mathrm{coh}}(X)$.  Then $\operatorname{length}_k \operatorname{Hom}(E, F[n]) \le \sum_{0 \le p
\le d} \operatorname{length}_k H^p(X, \mathcal{E}xt^{n - p}(E, F))$: by the local-to-global Ext
spectral sequence (`eq:local_to_global`), $\operatorname{Hom}(E, F[n])$ has a finite filtration
whose successive quotients are subquotients of the terms $E_2^{p, n - p}$
(`CategoryTheory.SpectralSequence.length_abutment_le_sum`). -/
theorem length_hom_shift_le_sum [IsNoetherian X] (n : ℤ) :
    letI := modulesLinearOverField k f
    Module.length k (E ⟶ F⟦n⟧) ≤ ∑ p ∈ Finset.range (d + 1), Module.length k
      (cohomologyOverField k f (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F (n - p)) p) := by
  let _ := modulesLinearOverField k f
  let G := ModuleCat.restrictScalars.{u} (Scheme.baseFieldToGlobalFunctions k f)
  have h := (abutsTo_localToGlobal E F hE hF).map G
  have h1 := SpectralSequence.length_abutment_le_sum h n 2 le_rfl
    ((Finset.range (d + 1)).image (fun p : ℕ ↦ (p : ℤ))) fun p hp ↦
      G.map_isZero (isZero_page_two_localToGlobal_of_lt_or_lt E F hE hF d hd p (n - p) (by
        by_contra h'
        exact hp (Finset.mem_image.2 ⟨p.toNat, Finset.mem_range.2 (by lia), by lia⟩)))
  rw [← (homologyRΓDerivedSheafHomLinearEquivOverField E F k f n).length_eq]
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_image fun _ _ _ _ h ↦ Int.ofNat_inj.1 h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨e⟩ := nonempty_iso_restrictScalars_page_two_localToGlobal E F k f p (n - p)
  exact e.toLinearEquiv.length_eq

include hE hF in
/-- For a proper scheme $X$ over a field $k$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the cohomology
$H^p(X, \mathcal{E}xt^q(E, F))$ is finite-dimensional
(`AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper`, [Stacks, Tag 02O6]). -/
theorem finite_cohomologyOverField_derivedSheafExt [IsProper f] (p : ℕ) (q : ℤ) :
    Module.Finite k (cohomologyOverField k f
      (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q) p) :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := isCoherent_derivedSheafExt E F hE hF q
  finiteDimensional_cohomologyOverField_of_isProper k f _ p

include hE hF in
/-- For a proper scheme $X$ over a field $k$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the vector spaces
$\operatorname{Hom}(E, F[n])$ are finite-dimensional
(`Stacks.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_ext_of_proper`,
[Stacks, Tag 0D0D]). -/
theorem finite_hom_shift [IsProper f] (n : ℤ) :
    letI := modulesLinearOverField k f
    Module.Finite k (E ⟶ F⟦n⟧) :=
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  Stacks.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_ext_of_proper (Over.mk f) E F
    ⟨hE.1.2, hE.2⟩ ⟨hF.1.1, hF.2⟩ n

include hE hF hd in
/-- Let $X$ be a proper scheme of Krull dimension at most $d$ over a field $k$ and $E, F \in
D^b_{\mathrm{coh}}(X)$.  Then $\dim_k \operatorname{Hom}(E, F[n]) \le \sum_{0 \le p \le d} \dim_k
H^p(X, \mathcal{E}xt^{n - p}(E, F))$.  The dimensions on the right are finite
(`AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper`, [Stacks, Tag 02O6]). -/
theorem finrank_hom_shift_le_sum [IsProper f] (n : ℤ) :
    letI := modulesLinearOverField k f
    Module.finrank k (E ⟶ F⟦n⟧) ≤ ∑ p ∈ Finset.range (d + 1), Module.finrank k
      (cohomologyOverField k f (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F (n - p)) p) := by
  let _ := modulesLinearOverField k f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have h := length_hom_shift_le_sum E F k f hE hF d hd n
  have hfin (p : ℕ) := finite_cohomologyOverField_derivedSheafExt E F k f hE hF p (n - p)
  have := finite_hom_shift E F k f hE hF n
  simp only [Module.length_eq_finrank] at h
  exact_mod_cast h

end FourierMukai.CompleteIntersection
