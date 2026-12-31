/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Zariski/StandardOpenCover.lean
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BasicOpenLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute

/-!
# Standard open coverings of a prime spectrum

A *standard open covering* of `D(f)` in the prime spectrum of a commutative ring is a finite family
of elements whose standard opens have the union `D(f)`; for `f = 1` it covers the spectrum.

## Main definitions

* `PrimeSpectrum.IsStandardOpenCover`, and `PrimeSpectrum.IsStandardOpenCoverOfSpectrum` for `f = 1`

## Main results

* `PrimeSpectrum.exists_finite_basicOpen_refinement`: every open cover of a standard open has a
  finite refinement by standard opens.
* `AlgebraicGeometry.Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top`: global
  sections of an affine scheme `X` give a standard open covering of `Spec Γ(X, ⊤)` exactly if their
  basic opens cover `X`.

## References

* [Stacks Project, Tag 01HS](https://stacks.math.columbia.edu/tag/01HS)
* [Stacks Project, Tag 01HT](https://stacks.math.columbia.edu/tag/01HT)
-/

@[expose] public section

open TopologicalSpace

universe u v w

add_to_stacks 01HS "invertible_on_smaller_open"
  PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
add_to_ega "I 1.3.2" "(a) ⇔ (f)" PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit

namespace PrimeSpectrum

/-- A family `D(g i)`, indexed by `Fin n`, is a standard open covering of `D(f)` when its
supremum is `D(f)`. -/
@[stacks 01HT "part (2)"]
def IsStandardOpenCover {R : Type u} [CommRing R] (f : R) {n : ℕ} (g : Fin n → R) : Prop :=
  ⨆ i, PrimeSpectrum.basicOpen (g i) = PrimeSpectrum.basicOpen f

/-- A standard open covering of `Spec R`, expressed as the case `D(1) = Spec R`. -/
@[stacks 01HT "part (1)"]
abbrev IsStandardOpenCoverOfSpectrum {R : Type u} [CommRing R] {n : ℕ} (g : Fin n → R) : Prop :=
  IsStandardOpenCover (1 : R) g

/-- Every open cover of a standard open in the prime spectrum has a finite
refinement by standard opens. -/
@[stacks 01HS "finite_standard_refinement"]
lemma exists_finite_basicOpen_refinement {R : Type u} [CommSemiring R]
    {ι : Type*} (f : R) (U : ι → Opens (PrimeSpectrum R))
    (hU : PrimeSpectrum.basicOpen f ≤ ⨆ i, U i) :
    ∃ (n : ℕ) (g : Fin n → R) (a : Fin n → ι),
      PrimeSpectrum.basicOpen f = ⨆ j, PrimeSpectrum.basicOpen (g j) ∧
        ∀ j, PrimeSpectrum.basicOpen (g j) ≤ U (a j) := by
  have h (p : PrimeSpectrum.basicOpen f) : ∃ (i : ι) (g : R), p.1 ∈ PrimeSpectrum.basicOpen g ∧
      PrimeSpectrum.basicOpen g ≤ U i ∧ PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU p.2)
    obtain ⟨_, ⟨g, rfl⟩, hp, hg⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p.1 ∈ U i ⊓ PrimeSpectrum.basicOpen f from ⟨hi, p.2⟩) (Opens.isOpen _)
    exact ⟨i, g, hp, hg.trans inf_le_left, hg.trans inf_le_right⟩
  choose a g hp hgU hgf using h
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isCompact_basicOpen f).elim_finite_subcover
    (fun p ↦ (PrimeSpectrum.basicOpen (g p) : Set (PrimeSpectrum R)))
    (fun p ↦ (PrimeSpectrum.basicOpen (g p)).isOpen)
    fun p h ↦ Set.mem_iUnion.mpr ⟨⟨p, h⟩, hp _⟩
  refine ⟨t.card, fun j ↦ g (t.equivFin.symm j), fun j ↦ a (t.equivFin.symm j),
    le_antisymm (fun p h ↦ ?_) (iSup_le fun j ↦ hgf _), fun j ↦ hgU _⟩
  obtain ⟨b, hb, hpb⟩ := Set.mem_iUnion₂.mp (ht h)
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨b, hb⟩, by simpa using hpb⟩

end PrimeSpectrum

open AlgebraicGeometry in
/-- For an affine scheme `X`, a finite family of global sections is a standard open cover of
`Spec Γ(X, ⊤)` exactly when the basic opens it defines cover `X`. -/
theorem AlgebraicGeometry.Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top
    {X : Scheme.{u}} [IsAffine X] {n : ℕ} (g : Fin n → Γ(X, ⊤)) :
    PrimeSpectrum.IsStandardOpenCoverOfSpectrum g ↔ (⨆ j, X.basicOpen (g j)) = ⊤ := by
  rw [PrimeSpectrum.IsStandardOpenCoverOfSpectrum, PrimeSpectrum.IsStandardOpenCover,
    PrimeSpectrum.basicOpen_one, PrimeSpectrum.iSup_basicOpen_eq_top_iff,
    ← (isAffineOpen_top X).iSup_basicOpen_eq_self_iff (s := Set.range g), iSup_range']
