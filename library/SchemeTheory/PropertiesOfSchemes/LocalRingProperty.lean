/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/LocalRingProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.CommutativeAlgebra.LocalProperties.StandardCover
public import Preliminaries.CommutativeAlgebra.Syntomic.SyntomicAt

/-!
# Local properties of rings

A property of commutative rings is local if it passes to the localizations at elements and can be
checked on finitely many of these whose elements generate the unit ideal.

## Main definitions

* `CommRing.PropertyIsLocal`: local properties of commutative rings ([Stacks, Tag 01OP]).
* `AlgebraicGeometry.IsLocally`: schemes that locally have a property of commutative rings ([Stacks,
  Tag 01OQ]).

## Main results

* `CommRing.isRegularRing_propertyIsLocal`: being Noetherian and regular is local ([Stacks, Tag
  01OT]).

## References

* [Stacks Project, Tag 01OP](https://stacks.math.columbia.edu/tag/01OP)
* [Stacks Project, Tag 01OQ](https://stacks.math.columbia.edu/tag/01OQ)
* [Stacks Project, Tag 01OS](https://stacks.math.columbia.edu/tag/01OS)
* [Stacks Project, Tag 01OT](https://stacks.math.columbia.edu/tag/01OT)
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace CommRing

/-- A property of commutative rings is local if it passes to the localizations at elements and holds
for a ring if it holds for finitely many of these whose elements generate the unit ideal ([Stacks,
Tag 01OP]). -/
@[stacks 01OP] structure PropertyIsLocal (P : ∀ (R : Type u) [CommRing R], Prop) : Prop where
  /-- The property passes to any ring realizing the localization away from an element. -/
  localizationAwayPreserves : ∀ {R : Type u} [hR : CommRing R] (f : R) (S : Type u)
    [hS : CommRing S] [Algebra R S] [IsLocalization.Away f S], @P R hR → @P S hS
  /-- The property descends from a finite standard open covering of the spectrum. -/
  ofLocalizationSpan : ∀ {R : Type u} [hR : CommRing R] {ι : Type u} [Finite ι] (f : ι → R),
    Ideal.span (Set.range f) = ⊤ → (∀ i, P (Localization.Away (f i))) → @P R hR

/-- Let `p` be a prime and `f` a family that generates the unit ideal. For some `i`, the
localization at `p` is a localization of `R[1/f i]` at a prime. -/
private theorem exists_away_prime_ringEquiv {R : Type u} [CommRing R] {ι : Type u} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) (p : Ideal R) [hp : p.IsPrime] :
    ∃ (i : ι) (q : Ideal (Localization.Away (f i))) (_ : q.IsPrime),
      Nonempty (Localization.AtPrime p ≃+* Localization.AtPrime q) := by
  obtain ⟨i, hfi⟩ : ∃ i, f i ∉ p := by
    by_contra h
    push Not at h
    exact hp.ne_top (top_le_iff.mp (hf ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
  have hdisj : Disjoint (Submonoid.powers (f i) : Set R) p :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime (f i)).mpr hfi
  have : (p.map (algebraMap R (Localization.Away (f i)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (f i)) _ p hp hdisj
  exact ⟨i, _, this, ⟨(Localization.AtPrime.algEquivMapAway (R := R) p (f i)
    (IsLocalization.under_map_of_isPrime_disjoint _ _ hp hdisj)).toRingEquiv⟩⟩

/-- Being Noetherian and regular is a local property of rings ([Stacks, Tag 01OT]). -/
@[stacks 01OT "part (2), regular rings"]
theorem isRegularRing_propertyIsLocal :
    PropertyIsLocal (fun (R : Type u) [CommRing R] ↦ IsRegularRing R) := by
  refine ⟨?_, ?_⟩
  · intro R _ f S _ _ _ _
    exact isRegularRing_of_isLocalization (Submonoid.powers f)
  · intro R _ ι _ f hf hlocal
    have : IsNoetherianRing R :=
      IsNoetherianRing.of_localizationSpan_range f hf fun i ↦ by
        have : IsRegularRing (Localization.Away (f i)) := hlocal i
        infer_instance
    rw [isRegularRing_iff]
    intro p hp
    obtain ⟨i, q, hq, ⟨e⟩⟩ := exists_away_prime_ringEquiv f hf p
    have : IsRegularRing (Localization.Away (f i)) := hlocal i
    exact IsRegularLocalRing.of_ringEquiv e.symm

end CommRing

namespace AlgebraicGeometry

/-- A scheme is locally `P` if every point has an affine open neighbourhood whose ring of sections
satisfies `P` ([Stacks, Tag 01OQ]). It is reducible, so that it can be used as the statement about
points. -/
@[stacks 01OQ] abbrev IsLocally (P : (R : Type u) → [CommRing R] → Prop) (X : Scheme.{u}) :
    Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ P Γ(X, U)

end AlgebraicGeometry
