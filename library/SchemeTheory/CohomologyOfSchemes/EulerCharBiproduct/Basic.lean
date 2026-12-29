/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharBiproduct/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree

/-!
# The Euler characteristic of a direct sum of *different* modules

`AlgebraicGeometry.eulerCharacteristic_biprodPow` gives `χ(X, 𝒢^{⊞ n}) = n · χ(X, 𝒢)` for the
powers of a *single* module, unconditionally. This file gives the heterogeneous statements

  `χ(X, 𝒜 ⊞ ℬ) = χ(X, 𝒜) + χ(X, ℬ)`  and  `χ(X, ⨁ⱼ ℰⱼ) = ∑ⱼ χ(X, ℰⱼ)`,

which are **not** unconditional: they carry the two facts that make `χ` well defined — finite
dimensionality of each `Hⁿ` over `k` ([Stacks, Tag 02O6]) and vanishing of all but finitely many
of them ([Stacks, Tag 01XJ]) — as hypotheses on the **summands only**.

## Why the hypotheses cannot be dropped

The equal-summand case escapes them because `Module.finrank k (Fin n → V) = n · Module.finrank k V`
holds for every `k`-vector space `V`, both sides being zero when `V` is infinite-dimensional and
`n` is positive (`Module.finrank_fun_fin`). The heterogeneous statement has no such escape:
`Module.finrank k (V × W) = Module.finrank k V + Module.finrank k W` is **false** for `V`
infinite-dimensional and `W` of dimension one, the left side being zero and the right side one.
So although the cohomology of a biproduct *is* the product of the cohomologies with no hypothesis
at all (`AlgebraicGeometry.nonempty_cohomologyOverField_biprod_linearEquiv`), the dimension count
needs finiteness, and the alternating sum needs the vanishing in order to be a finite sum at all.

That is why the proofs below go through the additivity of [Stacks, Tag 08AA] rather than through
the splitting: `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact_of_outer` already carries
exactly those two hypotheses for the two outer terms of a short exact sequence, and the biproduct
sits in the middle of the split short exact sequence
`AlgebraicGeometry.biprodShortComplex`. Nothing is assumed about the biproduct itself.

## Main results

* `AlgebraicGeometry.SheafOfModules.isCoherent_biproduct`: a finite biproduct of coherent modules
  is coherent.

## Implementation notes

**`HasFiniteBiproducts X.Modules` is not an instance**, although it is one term —
`CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts`, the category being abelian. It
is supplied here as a *local* instance, as in
`library/SchemeTheory/CohomologyOfSchemes/CohomologyFinitenessResolution/Basic.lean`, since a new
global
instance on `X.Modules` changes instance search for every consumer of this tree. The same fact at
a general site is `DCAG.Ch18.Sec28.Tag03EU.hasFiniteBiproducts_sheafOfModules`; it is not
used, because its file's import closure (the monoidal sheaf tensor, colimits of sheaves of
modules, flatness) is far larger than the one-line `of_hasFiniteProducts` it would replace.

Following that file, the **public** statements take `[HasBiproduct ℰ]` as a binder rather than
relying on the local instance: that is the more general statement, and a statement relying on the
local instance can fail to elaborate after a private induction has been elaborated. At a use site
the binder is discharged by `CategoryTheory.Limits.HasBiproduct.of_hasProduct ℰ`, the finite
products being available in an abelian category.

**The induction splits off one summand through the kernel sequence.**
`CategoryTheory.Limits.kernelBiproductπIso` identifies the biproduct over the complement of an
index with the kernel of the projection at it, so `0 ⟶ ⨁_{j ≠ i} ℰⱼ ⟶ ⨁ⱼ ℰⱼ ⟶ ℰᵢ ⟶ 0` is short
exact with the whole biproduct in the **middle**, the one position that needs no degree shift.
Mathlib states no decomposition of a `Fin (r + 1)`-indexed biproduct into a binary one, and none
is needed.

**No `@[stacks]` attribute is attached.** [Stacks, Tag 08AA] is not proved: what the statements
below assume is the content of Tags 02O6 and 01XJ for the summands, and the additivity they are
derived from assumes it for the outer two terms of its sequence.

## References

* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### A finite biproduct -/

attribute [local instance] hasFiniteBiproducts_modules

/-- A biproduct over an empty index type is a zero object. -/
private theorem isZero_biproduct_of_isEmpty {J : Type} [IsEmpty J] (E : J → X.Modules)
    [HasBiproduct E] : IsZero (⨁ E) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => isEmptyElim j

/-- Removing one index from a type with `m + 1` elements leaves `m` elements. -/
private theorem card_subtype_ne_eq {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (i : J)
    (hcard : Fintype.card J = m + 1) : Fintype.card {j // j ≠ i} = m := by
  rw [Fintype.card_subtype_compl (p := fun j => j = i), Fintype.card_subtype_eq, hcard]
  omega

/-- The kernel sequence of the projection of a biproduct to a summand is short exact. -/
private theorem shortExact_kernelSequence_biproduct_π {J : Type} (E : J → X.Modules)
    [HasBiproduct E] (i : J) : (ShortComplex.kernelSequence (biproduct.π E i)).ShortExact := by
  have : IsSplitEpi (biproduct.π E i) := IsSplitEpi.mk' ⟨biproduct.ι E i, by simp⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (inferInstanceAs (Epi (biproduct.π E i)))

/-- The induction behind `AlgebraicGeometry.SheafOfModules.isCoherent_biproduct`, on the number of
summands. -/
private theorem isCoherent_biproduct_aux :
    ∀ (N : ℕ) {J : Type} [Fintype J] (E : J → X.Modules), Fintype.card J = N →
      (∀ j, (E j).IsCoherent) → (⨁ E).IsCoherent := by
  classical
  intro N
  induction N with
  | zero =>
    intro J _ E hcard _
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard
    have hz := isZero_biproduct_of_isEmpty E
    exact SheafOfModules.isCoherent_of_isZero hz
  | succ N ih =>
    intro J _ E hcard h
    obtain ⟨i⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have hcard' := card_subtype_ne_eq i hcard
    have hSE := shortExact_kernelSequence_biproduct_π E i
    have hrest := ih (Subtype.restrict (fun j => j ≠ i) E) hcard' fun j => h j.1
    let P : ObjectProperty X.Modules := fun M => M.IsCoherent
    let : P.IsWeakSerreClass := _root_.SheafOfModules.coherentModules_isWeakSerreClass
    exact P.prop_X₂_of_shortExact hSE
      (P.prop_of_iso (kernelBiproductπIso E i).symm hrest) (h i)

/-- **A finite biproduct of coherent modules is coherent.** Coherent modules form a weak Serre
class ([Stacks, Tag 01BY]), so they contain the zero object and are closed under extensions; the
induction splits off one summand through the kernel sequence of its projection. -/
theorem SheafOfModules.isCoherent_biproduct {J : Type} [Finite J] (E : J → X.Modules)
    [HasBiproduct E] (h : ∀ j, (E j).IsCoherent) : (⨁ E).IsCoherent := by
  let _ := Fintype.ofFinite J
  exact isCoherent_biproduct_aux _ E rfl h

end AlgebraicGeometry

end
