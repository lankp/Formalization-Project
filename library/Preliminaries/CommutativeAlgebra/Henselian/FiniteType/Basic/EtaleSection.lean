/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/FiniteType/Basic/EtaleSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale

/-!
# Sections of étale algebras over a henselian local ring

Let `R` be a henselian local ring. An étale `R`-algebra has a section at every point over the
maximal ideal with trivial residue field extension. An algebra of finite type has finitely many
primes over the maximal ideal at which it is quasi-finite.
-/

@[expose] public section

universe u v

/-- An algebra of finite type over a local ring has finitely many primes over the maximal ideal at
which it is quasi-finite. See also [EGA, IV 5.7.9]. -/
lemma qf_primesOver_maximal_finite (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    {𝔮 : Ideal S | ∃ _ : 𝔮.IsPrime, 𝔮.LiesOver (IsLocalRing.maximalIdeal R) ∧
        Algebra.QuasiFiniteAt R 𝔮}.Finite := by
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  -- the closed fibre `S ⧸ I` is of finite type over the residue field, hence Noetherian
  let : Algebra (IsLocalRing.ResidueField R) (S ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R (IsLocalRing.ResidueField R) (S ⧸ I) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType (IsLocalRing.ResidueField R) (S ⧸ I) :=
    .of_restrictScalars_finiteType R _ _
  have : IsNoetherianRing (S ⧸ I) :=
    Algebra.FiniteType.isNoetherianRing (IsLocalRing.ResidueField R) _
  have hfin : I.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (minimalPrimes.finite_of_isNoetherianRing _).image _
  -- a prime over the maximal ideal at which `S` is quasi-finite is minimal over `I`
  refine hfin.subset fun 𝔮 ⟨_, h𝔮, _⟩ ↦ ⟨⟨‹_›, Ideal.map_le_iff_le_comap.mpr h𝔮.over.le⟩, ?_⟩
  rintro P ⟨_, hIP⟩ hP
  have hover := (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.under R P).ne_top
    (Ideal.map_le_iff_le_comap.mp hIP)
  exact (Algebra.QuasiFiniteAt.eq_of_le_of_under_eq hP (hover.symm.trans h𝔮.over)).ge

/-- Let `R'` be étale over a henselian local ring `R` and let `P` be a prime over the maximal ideal
with trivial residue field extension. There is a section `σ : R' → R` with `r' - σ r' ∈ P` for all
`r'`. See also [EGA, IV 18.5.11], [EGA, IV 18.8.1], [SGA, 1 III 3.3], [SGA, 3 VIB 5.6.1],
[EGA, IV 18.5.17]. -/
lemma henselian_etale_residue_point_section
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R']
    (P : Ideal R') [P.IsPrime] [P.LiesOver (IsLocalRing.maximalIdeal R)]
    (hres : Function.Bijective
      ⇑(Ideal.ResidueField.mapₐ (IsLocalRing.maximalIdeal R) P (Algebra.ofId R R')
          Ideal.LiesOver.over)) :
    ∃ σ : R' →ₐ[R] R, ∀ r' : R', r' - algebraMap R R' (σ r') ∈ P := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  -- the inverse of the isomorphism of residue fields gives a map `R' → κ(R)`
  let e₁ : IsLocalRing.ResidueField R ≃ₐ[R] 𝔪.ResidueField := .ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ 𝔪) _) 𝔪.bijective_algebraMap_quotient_residueField
  let e := e₁.trans (AlgEquiv.ofBijective _ hres)
  obtain ⟨σ, hσ, -⟩ := HenselianLocalRing.existsUnique_algHom_residue_of_etale (S := R)
    (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R R' P.ResidueField))
  refine ⟨σ, fun r' ↦ ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero,
    ← IsScalarTower.algebraMap_apply, ← e.commutes]
  exact e.symm_apply_eq.mp (hσ r').symm
