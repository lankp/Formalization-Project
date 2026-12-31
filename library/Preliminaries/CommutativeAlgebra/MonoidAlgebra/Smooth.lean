/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Smooth.Basic

import Preliminaries.CommutativeAlgebra.MonoidAlgebra.MapDomain

/-!
# Group algebras of lattices are smooth

## Main results

* `AddMonoidAlgebra.smooth`: the group algebra of a free abelian group of finite rank over a
  Noetherian ring is smooth.

## Tags

group algebra, Laurent polynomial, smooth algebra
-/

@[expose] public section

namespace AddMonoidAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module.Free ℤ M]

/-- The group algebra of a free abelian group is formally smooth. -/
theorem formallySmooth : Algebra.FormallySmooth R (AddMonoidAlgebra R M) := by
  let ι := Module.Free.ChooseBasisIndex ℤ M
  let b := Module.Free.chooseBasis ℤ M
  let g : (ι →₀ ℕ) →+ M :=
    b.repr.symm.toAddEquiv.toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hg : Function.Injective g :=
    b.repr.symm.injective.comp (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)
  let : Algebra (MvPolynomial ι R) (AddMonoidAlgebra R M) := (mapDomainRingHom R g).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) (AddMonoidAlgebra R M) := .of_algebraMap_eq fun r ↦ by
    change single (0 : M) r = mapDomain g (single (0 : ι →₀ ℕ) r)
    rw [mapDomain_single, map_zero]
  have := isLocalization_mapDomain (R := R) g hg ⊤ (fun _ _ ↦ AddGroup.isAddUnit _) fun x ↦ by
    let u := b.repr x
    refine ⟨u.mapRange Int.toNat rfl, (-u).mapRange Int.toNat rfl, trivial, ?_⟩
    refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h1 (v : ι →₀ ℕ) : b.repr (g v) i = (v i : ℤ) := by simp [g]
    rw [map_add, Finsupp.add_apply, h1, h1, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Finsupp.neg_apply]
    have h2 (m : ℤ) : m + ((-m).toNat : ℤ) = m.toNat := by lia
    exact h2 (u i)
  have : Algebra.FormallySmooth (MvPolynomial ι R) (AddMonoidAlgebra R M) :=
    .of_isLocalization ((AddSubmonoid.toSubmonoid ⊤).map (of R (ι →₀ ℕ)))
  exact .comp R (MvPolynomial ι R) _

/-- The group algebra of a free abelian group of finite rank over a Noetherian ring is smooth. -/
theorem smooth [IsNoetherianRing R] [Module.Finite ℤ M] :
    Algebra.Smooth R (AddMonoidAlgebra R M) where
  formallySmooth := formallySmooth R M
  finitePresentation := by
    have : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
    exact Algebra.FinitePresentation.of_finiteType.1 inferInstance

end AddMonoidAlgebra
