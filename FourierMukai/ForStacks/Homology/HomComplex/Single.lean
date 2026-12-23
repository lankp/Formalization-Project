/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Homology.ShortComplex.ModuleCatHomology
import FourierMukai.ForMathlib.RingTheory.Annihilator
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import StacksFrontier.Homology.HomComplex.ProjectiveRHom
import StacksFrontier.Homology.PseudoCoherent.Coherent
import StacksFrontier.RingTheory.Dualizing.LocalizationCriterion
import StacksFrontier.RingTheory.Ext.DerivedFiniteness

/-!
# The Hom complex into a module in degree zero, and Ext of finite modules

For a cochain complex $P^\bullet$ of modules over a commutative ring $R$ and an $R$-module $N$
placed in degree zero, the terms of $\operatorname{Hom}^\bullet(P^\bullet, N)$ are the modules
$\operatorname{Hom}_R(P^{-n}, N)$.  Over a Noetherian ring this gives finiteness of the modules
$\operatorname{Ext}^q_R(M, N) = H^q(R\operatorname{Hom}_R(M, N))$ for finite $M$ and $N$, and that
they are annihilated by the annihilator of $N$; these are used in the proof of
[Lan26l, Lemma 3.1].

## Main definitions

* `CochainComplex.homComplexRSingleXLinearEquiv`: the term of degree $n$ of
  $\operatorname{Hom}^\bullet(P^\bullet, N)$ is $\operatorname{Hom}_R(P^{-n}, N)$.

## Main results

* `StacksDraft.DerivedHom.finite_homology_derivedHom_single`: for finite modules $M$, $N$ over a
  Noetherian ring, $\operatorname{Ext}^q_R(M, N)$ is finite.
* `StacksDraft.DerivedHom.annihilator_le_annihilator_homology_derivedHom_single`: for a finite
  module $M$ and a module $N$ over a Noetherian ring, $\operatorname{Ext}^q_R(M, N)$ is annihilated
  by the annihilator of $N$.
* `StacksDraft.DerivedHom.finite_homology_derivedHom_quotient`,
  `StacksDraft.DerivedHom.le_annihilator_homology_derivedHom_quotient`: the case
  $M = N = R/I$.

## Implementation notes

The derived Hom is the functor of `StacksDraft.DerivedHom.derivedHomAdjunction`, at the standard
model of the derived category.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 066E, 064U, 0A66]
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace CochainComplex

variable {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R)

/-- The term of degree $n$ of the complex $\operatorname{Hom}^\bullet(P^\bullet, N)$, for a
module $N$ placed in degree zero, is $\operatorname{Hom}_R(P^{-n}, N)$. -/
def homComplexRSingleXLinearEquiv (n : ℤ) :
    (HomComplexR R P ((singleFunctor (ModuleCat.{u} R) 0).obj N)).X n ≃ₗ[R]
      (P.X (-n) →ₗ[R] N) :=
  (HomComplex.Cochain.toSingleLinearEquiv (R := R) (neg_add_cancel n)).trans
    ModuleCat.homLinearEquiv

/-- The terms of $\operatorname{Hom}^\bullet(P^\bullet, N)$ are annihilated by the annihilator
of $N$. -/
theorem annihilator_le_annihilator_homComplexR_single_X (n : ℤ) :
    Module.annihilator R N ≤ Module.annihilator R
      ((HomComplexR R P ((singleFunctor (ModuleCat.{u} R) 0).obj N)).X n) := by
  rw [(homComplexRSingleXLinearEquiv P N n).annihilator_eq]
  exact Module.annihilator_le_annihilator_linearMap _ _

end CochainComplex

namespace StacksDraft

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

namespace DerivedHom

section Representative

variable (M N : ModuleCat.{u} R) [Module.Finite R M]

/-- Let $R$ be a Noetherian ring, $M$ a finite $R$-module and $N$ an $R$-module.  There is a
complex $P^\bullet$ of finite free modules such that $\operatorname{Ext}^q_R(M, N) =
H^q(R\operatorname{Hom}_R(M, N))$ is the cohomology in degree $q$ of
$\operatorname{Hom}^\bullet(P^\bullet, N)$: $M$ is represented by a bounded above complex of
finite free modules
(`StacksDraft.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective`,
[Stacks, Tag 064U]), and $\operatorname{Hom}^\bullet(P^\bullet, N)$ computes
$R\operatorname{Hom}_R(M, N)$ (`StacksDraft.DerivedHom.projectiveHomComparison`,
[Stacks, Tag 0A66]). -/
theorem exists_linearEquiv_homology_derivedHom_single (q : ℤ) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ,
      (∀ i, Module.Finite R (P.X i)) ∧ (∀ i, Module.Free R (P.X i)) ∧
      Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
          ((derivedHomAdjunction (R := R)).hom.obj
            (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M),
              (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N))) ≃ₗ[R]
        ((CochainComplex.HomComplexR R P
          ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N)).sc q).homology) := by
  obtain ⟨-, -, h⟩ :=
    PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective.{u, u}
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) 0
  obtain ⟨P, α, hP, _, _⟩ :=
    h (Dualizing.isPseudoCoherent_singleFunctor_obj M)
      fun i hi ↦ DerivedCategory.isZero_of_isLE _ 0 i hi
  have (i : ℤ) : Projective (P.X i) :=
    have := (hP i).1
    have := (hP i).2
    ModuleCat.projective_of_categoryTheory_projective _
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N
  let e := (derivedHomAdjunction (R := R)).hom.mapIso (Iso.prod (asIso α).op
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app N)) ≪≫
    projectiveHomComparison.iso P L 0
  exact ⟨P, fun i ↦ (hP i).1, fun i ↦ (hP i).2,
    ⟨((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) q).app _).toLinearEquiv⟩⟩

/-- Let $R$ be a Noetherian ring and $M$, $N$ finite $R$-modules.  For every $q$, the module
$\operatorname{Ext}^q_R(M, N) = H^q(R\operatorname{Hom}_R(M, N))$ is finite
(`StacksDraft.DerivedHom.finite_homology_derivedHom`, whose hypotheses on $M$ and $N$ are
[Stacks, Tag 066E]). -/
theorem finite_homology_derivedHom_single [Module.Finite R N] (q : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
      ((derivedHomAdjunction (R := R)).hom.obj
        (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M),
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N))) :=
  have h (L : ModuleCat.{u} R) [Module.Finite R L] :=
    ((PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology _ 0 L).2.1.1
      (Dualizing.isPseudoCoherent_singleFunctor_obj L)).2
  finite_homology_derivedHom _ _ _ 0 0 inferInstance inferInstance (h M) (h N) q

/-- Let $R$ be a Noetherian ring, $M$ a finite $R$-module and $N$ an $R$-module.  For every $q$,
the module $\operatorname{Ext}^q_R(M, N) = H^q(R\operatorname{Hom}_R(M, N))$ is annihilated by the
annihilator of $N$: it is the cohomology of a complex whose terms are annihilated by it
(`exists_linearEquiv_homology_derivedHom_single`). -/
theorem annihilator_le_annihilator_homology_derivedHom_single (q : ℤ) :
    Module.annihilator R N ≤ Module.annihilator R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
        ((derivedHomAdjunction (R := R)).hom.obj
          (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M),
            (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N))) := by
  obtain ⟨P, _, _, ⟨e⟩⟩ := exists_linearEquiv_homology_derivedHom_single R M N q
  exact (CochainComplex.annihilator_le_annihilator_homComplexR_single_X P N q).trans
    ((ShortComplex.annihilator_X₂_le_annihilator_homology _).trans e.annihilator_eq.ge)

end Representative

/-- For an ideal $I$ of a Noetherian ring $R$ and every $q$, the $R$-module
$\operatorname{Ext}^q_R(R/I, R/I)$ is finite. -/
theorem finite_homology_derivedHom_quotient (I : Ideal R) (q : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
      ((derivedHomAdjunction (R := R)).hom.obj
        (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ I))),
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ I))))) :=
  finite_homology_derivedHom_single R _ _ q

/-- For an ideal $I$ of a Noetherian ring $R$ and every $q$, the $R$-module
$\operatorname{Ext}^q_R(R/I, R/I)$ is annihilated by $I$. -/
theorem le_annihilator_homology_derivedHom_quotient (I : Ideal R) (q : ℤ) :
    I ≤ Module.annihilator R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
      ((derivedHomAdjunction (R := R)).hom.obj
        (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ I))),
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ I))))) :=
  Ideal.annihilator_quotient.ge.trans
    (annihilator_le_annihilator_homology_derivedHom_single R
      (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ I)) q)

end DerivedHom

end StacksDraft
