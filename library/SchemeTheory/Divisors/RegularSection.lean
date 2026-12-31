/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelHypersurface
public import SchemeTheory.Divisors.RegularCodimension
public import SchemeTheory.Divisors.SectionCokernel
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Varieties.ExpectedCodimension

/-!
# Regular sections of modules of rank two

Let $s \colon N \to E$ be a section of a module of rank two on a Cohen–Macaulay scheme $X$ over a
field, twisted by an invertible module $N$, with cokernel $C$. If its zero locus $Z$ has codimension
two, then $s$ is a regular section. Outside $Z$ the module $C$ is invertible, so
$\mathbf{P}(C) \to X$ is an isomorphism over $X \setminus Z$.

## Main results

* `AlgebraicGeometry.IsZeroLocus.hasRegularCodimension`
* `AlgebraicGeometry.IsZeroLocus.isIso_projectiveBundleToBase_morphismRestrict`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing DCAG.Divisors DCAG.RelativeProj

universe u

namespace AlgebraicGeometry

variable {X Z : Scheme.{u}} {N E C : X.Modules} [N.IsQuasicoherent] [E.IsQuasicoherent] {s : N ⟶ E}
  (hN : Scheme.Modules.IsFiniteLocallyFreeOfRank N 1)
  (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) {i : Z ⟶ X} [IsClosedImmersion i]
  (hi : IsZeroLocus s i)

/-- The dimension of a Noetherian local ring falls at most by the number of the equations. -/
private theorem ringKrullDim_le_quotient_add_length {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (l : List R) (hl : ∀ r ∈ l, r ∈ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.ofList l) + l.length := by
  classical
  have h := ringKrullDim_le_ringKrullDim_quotient_add_card l.toFinset fun r hr ↦ by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hl r (by simpa using hr)
  have e : Ideal.span (l.toFinset : Set R) = Ideal.ofList l := by simp [Ideal.ofList]
  rw [e] at h
  exact h.trans (by gcongr; exact l.toFinset_card_le)

include hN hE hi in
/-- **A section of a module of rank two is regular if its zero locus has codimension two.** -/
theorem IsZeroLocus.hasRegularCodimension {k : Type u} [Field k] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hX : IsCohenMacaulay X)
    (hd : topologicalKrullDim Z + 2 ≤ topologicalKrullDim X) : HasRegularCodimension i 2 := by
  have := DCAG.Chow.isFinitePresentation_of_isFiniteLocallyFree E
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 hE).isFiniteLocallyFree
  have := AlgebraicGeometry.Scheme.Modules.isFiniteType_cokernel s
    (SheafOfModules.instIsFiniteTypeOfIsFinitePresentation E)
  have h (x : Z) : ∃ l : List (X.presheaf.stalk (i x)), l.length = 2 ∧
      IdealSheafData.stalk i.ker (i x) = Ideal.ofList l := by
    obtain ⟨a, b, e⟩ := hi.exists_stalk_ker_eq_span_pair hN hE (cokernel.condition s)
      (ShortComplex.exact_cokernel s) (i x)
    exact ⟨[a, b], rfl, e.trans (by simp [Ideal.ofList, Set.insert_def])⟩
  refine (hasRegularCodimension_iff_ringKrullDim hX h).2 fun x ↦ le_antisymm
    (ringKrullDim_stalk_add_le_of_isClosedImmersion f i (c := 2) hd x) ?_
  obtain ⟨_, -⟩ := ((isCohenMacaulay_tfae_stalk X).out 1 2).mp hX
  obtain ⟨l, hn, hl⟩ := h x
  have h' := ringKrullDim_le_quotient_add_length l fun r hr ↦
    stalk_ker_le_maximalIdeal i x (hl ▸ Ideal.subset_span hr)
  rwa [← hl, ringKrullDim_eq_of_ringEquiv (stalkClosedImmersionEquiv i x), hn] at h'

include hN hE hi in
/-- **The projective bundle of the cokernel is the base outside the zero locus.** -/
theorem IsZeroLocus.isIso_projectiveBundleToBase_morphismRestrict {u : E ⟶ C} [Epi u]
    [C.IsQuasicoherent] [C.IsFiniteType] {w : s ≫ u = 0} (hu : (ShortComplex.mk s u w).Exact)
    (U : X.Opens) (hU : Disjoint (U : Set X) (Set.range i)) :
    IsIso (projectiveBundleToBase X C ∣_ U) := by
  refine DCAG.RelativeProj.isIso_projectiveBundleToBase_morphismRestrict C U
    (isFiniteLocallyFreeOfRank_one_pullback_cokernel hN hE w hu U.ι ?_)
  rw [← hi.ker_eq_fittingIdeal hN hE w hu, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.Hom.ker_eq_top_iff_isEmpty]
  refine ⟨fun x ↦ Set.disjoint_left.1 hU (pullback.fst U.ι i x).2 ⟨pullback.snd U.ι i x, ?_⟩⟩
  exact (congr($(pullback.condition (f := U.ι) (g := i)) x)).symm

end AlgebraicGeometry
