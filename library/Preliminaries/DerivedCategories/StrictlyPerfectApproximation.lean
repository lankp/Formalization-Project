/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands

/-!
# Truncations of strictly perfect approximations

Let `G` be a complex of `𝒪_X`-modules on a ringed space without cohomology above degree `r`, and let
`α : P ⟶ G` be a morphism from a strictly perfect complex that is an isomorphism on the cohomology
above degree `m ≤ r` and an epimorphism in degree `m`.

## Main results

* `StrictlyPerfect.isStrictlyPerfect_truncLE`: the truncation `τ^{≤r}P` is strictly perfect if the
  cycles of `P` in degree `r` are a direct summand of a finite free module.
* `StrictlyPerfect.exists_isStrictlyPerfect_boundedAbove_of_approximation`: then `G` has an
  approximation with the same properties by a strictly perfect complex without terms above degree
  `r`.

## References

* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace StrictlyPerfect

universe u v w

/-! ### Statements that do not mention cohomology

The two closure properties of the direct-summand predicate are pure category theory, and the
existence of a section out of a finite free summand needs only the biproduct and
`SheafOfModules.unitHomEquiv`. None of the three mentions homology or sheafification, so all
three hold for a ringed space with independent ring and space universes; the two closure
properties hold at an arbitrary module universe `w` as well, while a section out of
`O_X^{⊕ n}` only makes sense at the module universe `u` where `O_X^{⊕ n}` lives. -/

/-! ### Truncating an approximation

From here on the ring and space universes of the ringed space agree and the module
universe agrees with them.  That is forced by instance availability rather than by typing:
every statement below mentions the cohomology of a complex of `O_X`-modules, and
`Abelian (StrictlyPerfect.OXMod X)` — hence `HomologicalComplex.HasHomology` — is found
only when all three coincide. -/

section Truncation

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}
variable {P G : CochainComplex (OXMod.{u, u} X) ℤ}

/-- Let `P ⟶ G` be a morphism of complexes that is an isomorphism on the cohomology above degree
`m ≤ r`. If `G` has no cohomology above degree `r`, then neither has `P`. -/
theorem isLE_of_isIso_homologyMap (m r : ℤ) (hmr : m ≤ r) (α : P ⟶ G)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hG : ∀ i : ℤ, r < i → IsZero (G.homology i)) : P.IsLE r := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have : IsIso (HomologicalComplex.homologyMap α i) := hiso i (hmr.trans_lt hi)
  exact (hG i hi).of_iso (asIso (HomologicalComplex.homologyMap α i))

/-- The truncation `τ^{≤r}P` has no terms above degree `r`. -/
theorem isZero_truncLE_X (P : CochainComplex (OXMod.{u, u} X) ℤ) (r : ℤ) {i : ℤ} (hi : r < i) :
    IsZero ((P.truncLE r).X i) :=
  (P.truncLE r).isZero_of_isStrictlyLE r i hi

/-- The truncation `τ^{≤r}P` of a strictly perfect complex is strictly perfect if the cycles of `P`
in degree `r` are a direct summand of a finite free module. -/
theorem isStrictlyPerfect_truncLE (hP : IsStrictlyPerfect P) (r : ℤ)
    (hcyc : IsDirectSummandOfFiniteFree (P.cycles r)) :
    IsStrictlyPerfect (P.truncLE r) where
  bounded := by
    refine Set.Finite.subset (hP.bounded.union (Set.finite_singleton r)) ?_
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    rcases lt_trichotomy i r with h | h | h
    · exact Or.inl fun hz ↦ hi (hz.of_iso (P.truncLEXIso r i h))
    · exact Or.inr (by simp [h])
    · exact absurd (isZero_truncLE_X P r h) hi
  directSummand i := by
    rcases lt_trichotomy i r with h | h | h
    · exact isDirectSummandOfFiniteFree_of_iso (P.truncLEXIso r i h) (hP.directSummand i)
    · subst h
      exact isDirectSummandOfFiniteFree_of_iso (P.truncLEXIsoCycles i) hcyc
    · exact isDirectSummandOfFiniteFree_of_isZero (isZero_truncLE_X P r h)

/-- Let `G` be a complex without cohomology above degree `r`, let `m ≤ r`, and let `α : P ⟶ G` be a
morphism from a strictly perfect complex that is an isomorphism on the cohomology above degree `m`
and an epimorphism in degree `m`. If the cycles of `P` in degree `r` are a direct summand of a
finite free module, then there is such a morphism from a strictly perfect complex without terms
above degree `r`. -/
theorem exists_isStrictlyPerfect_boundedAbove_of_approximation
    (hP : IsStrictlyPerfect P) (m r : ℤ) (hmr : m ≤ r)
    (hG : ∀ i : ℤ, r < i → IsZero (G.homology i)) (α : P ⟶ G)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m))
    (hcyc : IsDirectSummandOfFiniteFree (P.cycles r)) :
    ∃ Q : CochainComplex (OXMod.{u, u} X) ℤ, IsStrictlyPerfect Q ∧
      (∀ i : ℤ, r < i → IsZero (Q.X i)) ∧
      ∃ β : Q ⟶ G, (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
        Epi (HomologicalComplex.homologyMap β m) := by
  have : P.IsLE r := isLE_of_isIso_homologyMap m r hmr α hiso hG
  have hι : ∀ j : ℤ, IsIso (HomologicalComplex.homologyMap (P.ιTruncLE r) j) := fun j ↦
    (quasiIsoAt_iff_isIso_homologyMap _ j).1 (QuasiIso.quasiIsoAt (f := P.ιTruncLE r) j)
  refine ⟨P.truncLE r, isStrictlyPerfect_truncLE hP r hcyc,
    fun i hi ↦ isZero_truncLE_X P r hi, P.ιTruncLE r ≫ α, fun j hj ↦ ?_, ?_⟩
  · rw [HomologicalComplex.homologyMap_comp]
    exact IsIso.comp_isIso' (hι j) (hiso j hj)
  · rw [HomologicalComplex.homologyMap_comp]
    have := hι m
    exact epi_comp _ _

/-! ### The degree-`r` cycles of a strictly perfect complex

The hypothesis `hcyc` above is now reduced to a statement about sections. -/

end Truncation

end StrictlyPerfect

end
