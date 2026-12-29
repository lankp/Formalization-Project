/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/GeometricComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite free étale algebras realizing a separable residue field extension

Let `R` be a ring, `p` a prime of `R` and `κ(p)` its residue field, and let `L/κ(p)` be a finite
separable field extension. Stacks 00UD produces an *étale* `R`-algebra `R'` with a prime `p'` over
`p` and `κ(p') ≅ L`; its witness `R[x, 1/f']/(f)` is a localization and is not finite over `R`.
This file produces instead a *finite free* `R`-algebra with the same property, étale only at `p'`:
the algebra `R[x]/(f)` itself, for `f` a monic lift of the minimal polynomial of a primitive
element of `L/κ(p)`.

The reason for wanting the finite form is Stacks 0551 (Making the components of the generic fibre
geometrically irreducible). Its proof takes `V = Spec A` a nonempty affine open of the irreducible
base, `p = √(0)` the nilradical of `A`, `K = κ(p)` the function field, and a finite separable
`K'/K` over which all irreducible components of `X_{K'}` become geometrically irreducible; it then
sets `A' = A[T]/(P)` and must know that `A → A'` is *finite* free, that `Spec(A') → Spec(A)` is
étale at the unique prime over `p`, and that the residue field there is `K'`. That is exactly
`DCAG.GeometricComponents.exists_finite_free_isEtaleAt_liesOver_residueFieldRingEquiv` below.

## Main definitions

No new definitions are introduced.

## Main results

* `DCAG.GeometricComponents.etale_localizationAway_mk_derivative`: for monic `f : R[X]`, the
  localization of `R[x]/(f)` away from the image of `f'` is étale over `R`. This is the standard
  étale algebra `R[x, 1/f']/(f)` read through `AdjoinRoot`.
* `DCAG.GeometricComponents.isEtaleAt_of_derivative_notMem`: consequently `R[x]/(f)` is étale
  over `R` at every prime not containing the image of `f'`.
* `DCAG.GeometricComponents.exists_notMem_etale_localizationAway`: a module-finite finitely
  presented algebra that is étale at every prime over `p` becomes étale after inverting one
  element outside `p`, and `..._adjoinRoot` is that statement for `R[x]/(f)`.

## Implementation notes

The étaleness of `R[x, 1/f']/(f)` is Mathlib's: `StandardEtalePair R` asks for `f` monic together
with a `g` such that `f'` divides a power of `g` in `R[x]`, and `g = f'` satisfies this trivially,
so `StandardEtalePair.equivAwayAdjoinRoot` identifies the standard étale algebra of the pair
`(f, f')` with `Localization.Away (AdjoinRoot.mk f (derivative f))`. Étaleness *at a prime* is then
read off `Algebra.basicOpen_subset_etaleLocus_iff`, which turns a formally étale localization away
from an element into containment of its basic open in the étale locus; no appeal to the local
criterion of Stacks 00U6 (`Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal`) is needed, and in
particular neither flatness of `R_p → R'_{p'}` nor maximality of `p R'_{p'}` has to be checked.

The polynomial data — a monic `f ∈ R[x]` and a primitive element `β` of `L/κ(p)` with `f(β) = 0`
and `f'(β)` invertible — is the data the proof of Stacks 00UD extracts, by the primitive element
theorem followed by clearing denominators via `Polynomial.scaleRoots`. In this repository that
extraction lives as a private lemma inside `DCAG.Etale.ResidueFieldRealization` in
`library/Preliminaries/CommutativeAlgebra/Etale/ResidueFieldExtension.lean`, so it is reproved here
as
`DCAG.Etale.ResidueFieldRealization.exists_monic_aeval_eq_zero_and_adjoin_eq_top`; the two
should be merged into one public lemma when either file is promoted.

The isomorphism of residue field extensions is pinned exactly as in Stacks 00UD: as a ring
isomorphism `e : κ(p') ≃+* L` with `e ∘ Ideal.ResidueField.map p p' (algebraMap R R') =
algebraMap κ(p) L`, which is `κ(p)`-semilinearity of `e` for the canonical structures without
assuming an `Algebra κ(p) κ(p')` instance.

## References

* [Stacks Project, Tag 00UD](https://stacks.math.columbia.edu/tag/00UD)
* [Stacks Project, Tag 0551](https://stacks.math.columbia.edu/tag/0551)
-/

@[expose] public section

open Polynomial

universe u v

namespace DCAG.GeometricComponents

/-- For a monic `f : R[X]`, the pair `(f, f')` is a standard étale pair: `f'` divides the first
power of `f'`. -/
private noncomputable def standardEtalePairDerivative {R : Type u} [CommRing R] {f : R[X]}
    (hf : f.Monic) : StandardEtalePair R :=
  ⟨f, hf, derivative f, ⟨1, 0, 1, by ring⟩⟩

/-- **The standard étale algebra of a monic polynomial.** For monic `f : R[X]` the localization of
`R[x]/(f)` away from the image of the derivative `f'` is étale over `R`. -/
@[ega "IV 18.4.2" "(i), special case, (ii)"]
public theorem etale_localizationAway_mk_derivative {R : Type u} [CommRing R] {f : R[X]}
    (hf : f.Monic) : Algebra.Etale R (Localization.Away (AdjoinRoot.mk f (derivative f))) :=
  Algebra.Etale.of_equiv (standardEtalePairDerivative hf).equivAwayAdjoinRoot

/-- **`R[x]/(f)` is étale over `R` away from the derivative.** For monic `f : R[X]`, the algebra
`R[x]/(f)` is étale over `R` at every prime that does not contain the image of `f'`. -/
public theorem isEtaleAt_of_derivative_notMem {R : Type u} [CommRing R] {f : R[X]} (hf : f.Monic)
    (q : Ideal (AdjoinRoot f)) [q.IsPrime] (hq : AdjoinRoot.mk f (derivative f) ∉ q) :
    Algebra.IsEtaleAt R q :=
  have := etale_localizationAway_mk_derivative hf
  (Algebra.basicOpen_subset_etaleLocus_iff.mpr inferInstance)
    (show (⟨q, ‹_›⟩ : PrimeSpectrum (AdjoinRoot f)) ∈ PrimeSpectrum.basicOpen _ from hq)

/-- **Spreading out étaleness over the fibre of a finite algebra.** A module-finite, finitely
presented `R`-algebra `A` that is étale over `R` at every prime lying over a prime `p` of `R` is
étale over `R` after inverting a single element outside `p`.

This is the last step of the proof of Stacks 0551: "since `g` is finite and `q` is the only point
lying over `p` we see that `Z = g(Y' ∖ W)` is a closed subset of `V` not containing `p`; hence
after replacing `V` by a principal affine open of `V` which does not meet `Z` we obtain that `g` is
finite étale." The non-étale locus is closed because the étale locus is open for a finitely
presented algebra, and its image is closed because a module-finite algebra is integral, so
`Spec(A) → Spec(R)` is a closed map. -/
public theorem exists_notMem_etale_localizationAway {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Algebra.FinitePresentation R A] (p : Ideal R) [p.IsPrime]
    (hetale : ∀ (q : Ideal A) [q.IsPrime], q.LiesOver p → Algebra.IsEtaleAt R q) :
    ∃ h ∉ p, Algebra.Etale R (Localization.Away (algebraMap R A h)) := by
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R _
  set Z : Set (PrimeSpectrum A) := (Algebra.etaleLocus R A)ᶜ
  have hWclosed : IsClosed (PrimeSpectrum.comap (algebraMap R A) '' Z) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (fun x => Algebra.IsIntegral.isIntegral x) _
      Algebra.isOpen_etaleLocus.isClosed_compl
  have hpW : (⟨p, ‹_›⟩ : PrimeSpectrum R) ∉ PrimeSpectrum.comap (algebraMap R A) '' Z := by
    rintro ⟨Q, hQZ, hQ⟩
    exact hQZ (hetale Q.asIdeal ⟨congrArg PrimeSpectrum.asIdeal hQ.symm⟩)
  obtain ⟨_, ⟨h, rfl⟩, hph, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpW
      hWclosed.isOpen_compl
  refine ⟨h, hph, ?_⟩
  rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
  intro Q hQ
  by_contra hQn
  exact hsub (show PrimeSpectrum.comap (algebraMap R A) Q ∈ _ by
    simpa [PrimeSpectrum.mem_basicOpen] using hQ) ⟨Q, hQn, rfl⟩

end DCAG.GeometricComponents

end
