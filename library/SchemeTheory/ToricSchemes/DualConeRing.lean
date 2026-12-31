/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import SchemeTheory.ToricSchemes.ConeDuality
public import SchemeTheory.ToricSchemes.Variety.Basic
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Ring
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization
import SchemeTheory.ToricSchemes.ConeCohenMacaulay

/-!
# The ring of an affine toric variety

Let `σ` be a strongly convex rational cone in $K ⊗ \mathrm{Hom}(M, ℤ)$ for a lattice `M`.  The ring
$k[σ^∨ ∩ M]$ is a subalgebra of $k[M]$, normal, Noetherian and Cohen-Macaulay.

## Main definitions

* `DCAG.Toric.monoidSubalgebraEquiv`: the monoid ring $k[S]$ as a subalgebra of $k[M]$.

## Main results

* `DCAG.Toric.isIntegrallyClosed_monoidSubalgebra`: $k[σ^∨ ∩ M]$ is normal.
* `DCAG.Toric.isCohenMacaulayRing_monoidSubalgebra`: $k[σ^∨ ∩ M]$ is Cohen-Macaulay.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, monoid ring, normal ring, Cohen-Macaulay ring
-/

@[expose] public section

open Module AddMonoidAlgebra
open scoped TensorProduct

universe u

namespace DCAG.Toric

section Submonoid

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M]

/-- $k[S]$ is contained in $k[M]$. -/
theorem mapDomain_subtype_injective (S : AddSubmonoid M) :
    Function.Injective (mapDomainRingHom k S.subtype) := mapDomain_injective Subtype.val_injective

/-- An element of $k[M]$ whose exponents lie in `S` comes from $k[S]$. -/
theorem exists_mapDomain_eq {S : AddSubmonoid M} {g : k[M]} (h : (g.coeff.support : Set M) ⊆ S) :
    ∃ x : k[S], mapDomainRingHom k S.subtype x = g := (mem_monoidSubalgebra k).2 h

/-- The coefficients of the image of an element of $k[S]$ in $k[M]$. -/
theorem coeff_mapDomain_subtype {S : AddSubmonoid M} (x : k[S]) (u : S) :
    (mapDomainRingHom k S.subtype x).coeff u = x.coeff u :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x.coeff u

/-- The monoid ring $k[S]$ is isomorphic to the subalgebra of $k[M]$ of the elements with exponents
in `S`. -/
noncomputable def monoidSubalgebraEquiv (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (S : AddSubmonoid M) : k[S] ≃ₐ[k] monoidSubalgebra k S :=
  AlgEquiv.ofInjective _ (mapDomain_injective Subtype.val_injective)

/-- The isomorphism is the inclusion of $k[S]$ in $k[M]$. -/
@[simp]
theorem coe_monoidSubalgebraEquiv (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (S : AddSubmonoid M) (x : k[S]) :
    (monoidSubalgebraEquiv k S x : k[M]) = mapDomainRingHom k S.subtype x := rfl

end Submonoid

/-- The monoid ring of a submonoid of a lattice is a domain. -/
theorem isDomain_addMonoidAlgebra_addSubmonoid {k : Type*} [CommRing k] [IsDomain k] {M : Type*}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (S : AddSubmonoid M) : IsDomain k[S] :=
  have := AddMonoidAlgebra.isDomain k M
  (mapDomain_subtype_injective S).isDomain

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {K : Type*} [Field K]
  [LinearOrder K] [IsStrictOrderedRing K] {σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)}

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The monoid $σ^∨ ∩ M$ is given by finitely many inequalities. -/
theorem IsRationalCone.exists_family (hσ : IsRationalCone σ) :
    ∃ t : Finset (Dual ℤ M), ∀ u, u ∈ dualMonoid σ ↔ ∀ w : t, 0 ≤ (w : Dual ℤ M) u := by
  obtain ⟨t, ht⟩ := hσ.exists_finset_mem_dualMonoid_iff
  exact ⟨t, fun u ↦ by simp [ht]⟩

/-- The ring $k[σ^∨ ∩ M]$ of a rational cone `σ` is normal, for a normal domain `k`
[Dan78]. -/
theorem isIntegrallyClosed_monoidSubalgebra (k : Type*) [CommRing k] [IsDomain k]
    [IsIntegrallyClosed k] (hσ : IsRationalCone σ) :
    IsIntegrallyClosed (monoidSubalgebra k (dualMonoid σ)) := by
  obtain ⟨t, ht⟩ := hσ.exists_family
  have := isIntegrallyClosed_addMonoidAlgebra k ht
  exact .of_equiv (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv

omit [Module.Free ℤ M] in
/-- The ring $k[σ^∨ ∩ M]$ of a rational cone `σ` is Noetherian. -/
theorem isNoetherianRing_monoidSubalgebra (k : Type*) [Field k] (hσ : IsRationalCone σ) :
    IsNoetherianRing (monoidSubalgebra k (dualMonoid σ)) := by
  obtain ⟨t, ht⟩ := hσ.exists_family
  have := finiteType_addMonoidAlgebra k ht
  have : IsNoetherianRing k[dualMonoid σ] := Algebra.FiniteType.isNoetherianRing k _
  exact isNoetherianRing_of_ringEquiv _ (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv

/-- The ring $k[σ^∨ ∩ M]$ of a rational cone `σ` over a field `k` is Cohen-Macaulay
[Dan78, Theorem 3.4]. -/
theorem isCohenMacaulayRing_monoidSubalgebra (k : Type*) [Field k] (hσ : IsRationalCone σ)
    [IsNoetherianRing (monoidSubalgebra k (dualMonoid σ))] :
    IsCohenMacaulayRing (monoidSubalgebra k (dualMonoid σ)) := by
  obtain ⟨t, ht⟩ := hσ.exists_family
  exact (isCohenMacaulayRing_iff_isCohenMacaulay _).2 (.of_ringEquiv
    (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv (isCohenMacaulay_addMonoidAlgebra ht k))

end DCAG.Toric
