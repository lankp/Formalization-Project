/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/ProjectiveCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.DirectSum.ProjectiveCountablyGenerated
import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
import Preliminaries.CommutativeAlgebra.MittagLeffler.Basic
import Preliminaries.CommutativeAlgebra.MittagLeffler.DirectSum
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# A characterization of projective modules

## Main results

* `Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span`: a module is
  projective if and only if it is flat, Mittag-Leffler and a direct sum of countably generated
  modules.

## References

* [Stacks Project, Tag 059Z](https://stacks.math.columbia.edu/tag/059Z)
-/

@[expose] public section

universe u v

namespace DCAG.MittagLeffler.ProjectiveCriterion

open _root_.DirectSum

/-- A submodule `N` of `M` is countably generated as a module in its own right if and only if it is
spanned by a countable subset of `M`: spanning sets match along `N.subtype`, by taking the image
one way and the preimage the other. -/
private lemma exists_countable_span_eq_top_iff {R : Type*} {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (N : Submodule R M) :
    (∃ s : Set ↥N, s.Countable ∧ Submodule.span R s = ⊤) ↔
      ∃ t : Set M, t.Countable ∧ Submodule.span R t = N := by
  constructor
  · rintro ⟨s, hs, hsp⟩
    exact ⟨N.subtype '' s, hs.image _, by
      rw [← Submodule.map_span, hsp, Submodule.map_top, Submodule.range_subtype]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht.preimage Subtype.val_injective, Submodule.span_span_coe_preimage⟩

/-- A flat Mittag-Leffler direct sum of countably generated `R`-modules is projective: every
summand of it is flat (`Module.Flat.directSum_iff`) and Mittag-Leffler (Stacks 059P) and countably
generated, hence projective by Stacks 059X, and a direct sum of projective modules is projective.
-/
private lemma projective_directSum_of_mittagLeffler (R : Type u) [CommRing R] [Small.{v} R]
    {ι : Type v} (N : ι → Type v) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [Module.Flat R (⨁ i, N i)] (hML : _root_.Module.IsMittagLefflerKerEq R (⨁ i, N i))
    (hcg : ∀ i, ∃ s : Set (N i), s.Countable ∧ Submodule.span R s = ⊤) :
    Module.Projective R (⨁ i, N i) :=
  have : ∀ i, Module.Projective R (N i) := fun i =>
    have := Module.Flat.directSum_iff.mp ‹Module.Flat R (⨁ i, N i)› i
    Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated R (N i)
      ((isMittagLeffler_def_iff R (N i)).mpr ((Module.mittagLeffler_directSum_iff R N).mp hML i))
      (hcg i)
  inferInstance

/-- A flat Mittag-Leffler module presented as the internal direct sum of an independent set `S` of
countably generated submodules is projective. The presentation as a *set* of submodules is the form
Stacks 058W, 058X, 058Y and 0590 state their decompositions in; the equivalence with `⨁ N : S, N`
is what carries the hypotheses over to `projective_directSum_of_mittagLeffler`. -/
private lemma projective_of_mittagLeffler_of_sSupIndep_countable_span (R : Type u) [CommRing R]
    [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hML : _root_.Module.IsMittagLefflerKerEq R M) {S : Set (Submodule R M)}
    (hindep : sSupIndep S) (htop : sSup S = ⊤)
    (hcg : ∀ N ∈ S, ∃ t : Set M, t.Countable ∧ Submodule.span R t = N) :
    Module.Projective R M := by
  classical
  let e : (⨁ N : ↥S, ↥(N : Submodule R M)) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
        ⟨(sSupIndep_iff S).mp hindep, (sSup_eq_iSup' S).symm.trans htop⟩)
  have := Module.Flat.of_linearEquiv e
  have := projective_directSum_of_mittagLeffler R (fun N : ↥S => ↥(N : Submodule R M))
    (Module.mittagLeffler_of_linearEquiv e hML)
    fun N => (exists_countable_span_eq_top_iff _).mpr (hcg N N.2)
  exact Module.Projective.of_equiv e

/-- Let `R` be a commutative ring and `M` an `R`-module. Then `M` is projective if and only if (1)
`M` is flat, (2) `M` is Mittag-Leffler, and (3) `M` is a direct sum of countably generated
`R`-modules. Being Mittag-Leffler is spelled out in the intrinsic form 059E (1): every map
`f : P → M` from a finitely presented module dominates and is dominated by a map `g : P → Q` into a
finitely presented module, domination meaning `Ker(f ⊗ id_T) = Ker(g ⊗ id_T)` for every `R`-module
`T`. Being a direct sum of countably generated modules is spelled internally, as in 058W and 058Y:
an independent set of submodules of `M` with supremum `⊤`, each spanned by a countable set. -/
@[stacks 059Z "Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M, 059N,
059P, 059R, 05CQ, 05D6 and 059X; the direct sum decomposition internally, as an independent set of
submodules of `M` with supremum `⊤`, as in 058W and 058Y, with countable generation as a countable
spanning set, as in 0590. Test data in the universe of `M`, whence `Small.{v} R`."]
public theorem
    _root_.Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span
    (R : Type u) [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    Module.Projective R M ↔
      Module.Flat R M ∧
        (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
            (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
              (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (T : Type v) [AddCommGroup T]
                [Module R T], LinearMap.ker (f.rTensor T) = LinearMap.ker (g.rTensor T)) ∧
        (∃ S : Set (Submodule R M), sSupIndep S ∧ sSup S = ⊤ ∧
          ∀ N ∈ S, ∃ t : Set M, t.Countable ∧ Submodule.span R t = N) := by
  refine ⟨fun _ => ⟨inferInstance, Module.mittagLeffler_of_projective R M, ?_⟩,
    fun ⟨_, hML, S, hindep, htop, hcg⟩ =>
      projective_of_mittagLeffler_of_sSupIndep_countable_span R hML hindep htop hcg⟩
  obtain ⟨S, hindep, htop, hS⟩ :=
    Submodule.exists_sSupIndep_countable_span_projective_of_projective (R := R) (M := M)
  exact ⟨S, hindep, htop, fun N hN => (hS N hN).1⟩

end DCAG.MittagLeffler.ProjectiveCriterion

end
