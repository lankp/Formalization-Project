/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Gluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Dualizing complexes on an open cover

Let `A` be a Noetherian ring and let `f : ι → A` generate the unit ideal. If the localizations of
`K ∈ D(A)` at the `f i` are dualizing complexes, then `K` is bounded with finite cohomology. These
are two of the three conditions for a dualizing complex.

## Main results

* `Dualizing.isPseudoCoherent_of_localizations`: `K` is pseudo-coherent.
* `Dualizing.finite_homology_of_localizations`: the cohomology of `K` is finite.
* `Dualizing.isGE_and_isLE_of_localizations`: `K` is bounded.

## References

* [Stacks Project, Tag 0A7H](https://stacks.math.columbia.edu/tag/0A7H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u w

namespace Dualizing

/-- The cohomology of an object of injective amplitude in `[a, b]` vanishes outside `[a, b]`. -/
theorem isZero_homology_of_hasInjectiveAmplitude {A : Type u} [CommRing A]
    {K : DerivedCategory (ModuleCat.{u} A)} {a b : ℤ}
    (h : DCAG.InjectiveDimension.HasInjectiveAmplitude K a b) (n : ℤ)
    (hn : n < a ∨ b < n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
  obtain ⟨I, hGE, hLE, -, ⟨e⟩⟩ := h
  have := hGE
  have := hLE
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapIso e)
  rcases hn with hn | hn
  · exact DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj I) a n hn
  · exact DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj I) b n hn

section Cover

variable {A : Type u} [CommRing A] {ι : Type w} (f : ι → A)

/-- A family that generates the unit ideal has a finite subfamily that generates it. -/
theorem exists_finite_index_set_span_eq_top (hspan : Ideal.span (Set.range f) = ⊤) :
    ∃ s : Set ι, s.Finite ∧ Ideal.span (Set.range fun i : s ↦ f i.1) = ⊤ := by
  classical
  obtain ⟨t, hsub, htop⟩ := (Ideal.span_eq_top_iff_finite (Set.range f)).mp hspan
  have hchoice : ∀ x : (t : Set A), ∃ i : ι, f i = x.1 := fun x ↦ hsub x.2
  choose idx hidx using hchoice
  refine ⟨Set.range idx, Set.finite_range idx, top_unique ?_⟩
  rw [← htop]
  exact Ideal.span_mono fun x hx ↦ ⟨⟨idx ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, hidx ⟨x, hx⟩⟩

/-- Let `f` generate the unit ideal. If the cohomology in degree `n` of the localizations of `K` at
the `f i` vanishes, then so does that of `K`. -/
theorem isZero_homology_of_localizations (hspan : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (h : ∀ i, IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (Localization.Away (f i))) n).obj
        ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, u} (f i)).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine Module.subsingleton_of_localizationSpan_range f hspan fun i ↦ ?_
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((h i).of_iso
      (DCAG.PseudoCoherence.localizationAwayHomologyIso.{u, u} (f i) K n).symm)

variable [IsNoetherianRing A]

/-- A dualizing complex over a Noetherian ring is pseudo-coherent. -/
theorem isPseudoCoherent_of_isDualizingComplex
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    DCAG.PseudoCoherence.IsPseudoCoherent K := by
  obtain ⟨a, b, hamp⟩ := hK.finiteInjectiveDimension
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    K 0 A).2.1.mpr
    ⟨⟨b, fun n hn ↦ isZero_homology_of_hasInjectiveAmplitude hamp n (Or.inr hn)⟩,
      hK.finiteCohomology⟩

/-- Let `f` generate the unit ideal. If the localizations of `K` at the `f i` are dualizing
complexes, then `K` is pseudo-coherent. -/
theorem isPseudoCoherent_of_localizations (hspan : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : ∀ i, IsDualizingComplex
      ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, u} (f i)).obj K)) :
    DCAG.PseudoCoherence.IsPseudoCoherent K := by
  obtain ⟨s, hsfin, hspan'⟩ := exists_finite_index_set_span_eq_top f hspan
  have : Finite s := hsfin
  refine (DCAG.PseudoCoherence.isPseudoCoherentFrom_and_isPseudoCoherent_of_localization
    (fun i : s ↦ f i.1) hspan' K 0).2 fun i ↦ ?_
  exact isPseudoCoherent_of_isDualizingComplex _ (hK i.1)

/-- Let `f` generate the unit ideal. If the localizations of `K` at the `f i` are dualizing
complexes, then the cohomology of `K` is finite. -/
theorem finite_homology_of_localizations (hspan : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : ∀ i, IsDualizingComplex
      ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, u} (f i)).obj K))
    (n : ℤ) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) :=
  ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology K 0 A).2.1.mp
    (isPseudoCoherent_of_localizations f hspan K hK)).2 n

/-- Let `f` generate the unit ideal. If the localizations of `K` at the `f i` are dualizing
complexes, then `K` is bounded. -/
theorem isGE_and_isLE_of_localizations (hspan : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : ∀ i, IsDualizingComplex
      ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, u} (f i)).obj K)) :
    ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b := by
  classical
  obtain ⟨s, hsfin, hspan'⟩ := exists_finite_index_set_span_eq_top f hspan
  have : Finite s := hsfin
  choose a b hab using fun i : s ↦ (hK i.1).finiteInjectiveDimension
  obtain ⟨a', ha'⟩ := Finite.bddBelow_range a
  obtain ⟨b', hb'⟩ := Finite.bddAbove_range b
  refine ⟨a', b', (DerivedCategory.isGE_iff K a').2 fun n hn ↦ ?_,
    (DerivedCategory.isLE_iff K b').2 fun n hn ↦ ?_⟩
  · refine isZero_homology_of_localizations (fun i : s ↦ f i.1) hspan' K n fun i ↦ ?_
    exact isZero_homology_of_hasInjectiveAmplitude (hab i) n
      (Or.inl (lt_of_lt_of_le hn (ha' ⟨i, rfl⟩)))
  · refine isZero_homology_of_localizations (fun i : s ↦ f i.1) hspan' K n fun i ↦ ?_
    exact isZero_homology_of_hasInjectiveAmplitude (hab i) n
      (Or.inr (lt_of_le_of_lt (hb' ⟨i, rfl⟩) hn))

end Cover

end Dualizing
