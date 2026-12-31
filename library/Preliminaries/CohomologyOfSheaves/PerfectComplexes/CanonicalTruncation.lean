/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/CanonicalTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone
import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE

/-!
# Canonical truncation and perfectness

Let `K` be a complex of `O_X`-modules without cohomology in degrees below `a` that locally has a
strictly perfect approximation `P` in degrees `≥ a`. If the opcycles of `P` in degree `a` are
locally a direct summand of a finite free module, then the truncation of `P` in degrees `≥ a` is
locally a strictly perfect model of `K`, so `K` is perfect. This is a step in the proof of
[Stacks, Tag 08CP].

## Main results

* `DCAG.Cohomology.PerfectCanonicalTruncation.quasiIso_truncGEMap`: a map that is an isomorphism on
  cohomology in degrees `≥ n` is a quasi-isomorphism after truncation in degrees `≥ n`.
* `DCAG.Cohomology.PerfectCanonicalTruncation.isStrictlyPerfect_truncGE`: the truncation of a
  strictly perfect complex is strictly perfect if the opcycles are a direct summand of a finite free
  module.
* `DCAG.Cohomology.PerfectCanonicalTruncation.isPerfect_of_local_approximation_of_opcycles`: the
  criterion for objects of the derived category.

## References

* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace DCAG.Cohomology.PerfectCanonicalTruncation

universe u d v₁ u₁

section Abstract

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- A map of complexes that is an isomorphism on cohomology in degrees `≥ n` is a quasi-isomorphism
after canonical truncation in degrees `≥ n`. -/
theorem quasiIso_truncGEMap {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)
    (h : ∀ i : ℤ, n ≤ i → IsIso (HomologicalComplex.homologyMap φ i)) :
    QuasiIso (CochainComplex.truncGEMap φ n) := by
  rw [CochainComplex.quasiIso_truncGEMap_iff]
  intro i hi
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact h i hi

end Abstract

variable {X : RingedSpace.{u, u}}

/-- The canonical truncation of a strictly perfect complex in degrees `≥ a` is strictly perfect if
its opcycles in degree `a` are a direct summand of a finite free module. -/
theorem isStrictlyPerfect_truncGE {P : CochainComplex (OXMod.{u, u} X) ℤ}
    (hP : IsStrictlyPerfect P) (a : ℤ)
    (hop : IsDirectSummandOfFiniteFree (HomologicalComplex.opcycles P a)) :
    IsStrictlyPerfect (P.truncGE a) where
  bounded := by
    refine Set.Finite.subset (hP.bounded.union (Set.finite_singleton a)) ?_
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or,
      not_not] at hcon
    refine hi ?_
    rcases lt_trichotomy i a with h | rfl | h
    · exact (P.truncGE a).isZero_of_isStrictlyGE a i h
    · exact absurd rfl hcon.2
    · exact IsZero.of_iso hcon.1 (P.truncGEXIso a i h)
  directSummand := by
    intro i
    rcases lt_trichotomy i a with h | rfl | h
    · exact isDirectSummandOfFiniteFree_of_isZero
        ((P.truncGE a).isZero_of_isStrictlyGE a i h)
    · exact isDirectSummandOfFiniteFree_of_iso (P.truncGEXIsoOpcycles i) hop
    · exact isDirectSummandOfFiniteFree_of_iso (P.truncGEXIso a i h) (hP.directSummand i)

/-- Let `K` be a complex of `O_X`-modules without cohomology in degrees below `a`. If near every
point there are a strictly perfect complex `P` whose opcycles in degree `a` are a direct summand of
a finite free module, and a map `P ⟶ K|_U` that is an isomorphism on cohomology in degrees `≥ a`,
then `K` is perfect. -/
theorem isPerfectComplex_of_local_truncGE (K : CochainComplex (OXMod.{u, u} X) ℤ) (a : ℤ)
    (hK : ∀ i : ℤ, i < a → IsZero (K.homology i))
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        IsDirectSummandOfFiniteFree (HomologicalComplex.opcycles P a) ∧
        ∃ α : P ⟶ RingedSpace.restrictComplex K U,
          ∀ j : ℤ, a ≤ j → IsIso (HomologicalComplex.homologyMap α j)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfectComplex K := by
  refine AlgebraicGeometry.RingedSpace.isPerfectComplex_of_local_roofs fun x ↦ ?_
  obtain ⟨U, hxU, P, hP, hop, α, hα⟩ := h x
  exact ⟨U, hxU, P.truncGE a, isStrictlyPerfect_truncGE hP a hop,
    CochainComplex.quasiIsoRoof_iff.2 ⟨_, CochainComplex.truncGEMap α a,
      (RingedSpace.restrictComplex K U).πTruncGE a,
      quasiIso_truncGEMap α a hα, (CochainComplex.quasiIso_πTruncGE_iff _ a).2
        ((CochainComplex.isGE_iff _ a).2 fun i hi ↦
          (HomologicalComplex.exactAt_iff_isZero_homology _ i).2
            (isZero_homology_restrictComplex K i (hK i hi)))⟩⟩

/-- The statement of `isPerfectComplex_of_local_truncGE` where the opcycles are only locally a
direct summand of a finite free module. -/
theorem isPerfectComplex_of_local_truncGE_of_shrink (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (a : ℤ) (hK : ∀ i : ℤ, i < a → IsZero (K.homology i))
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        (∃ α : P ⟶ RingedSpace.restrictComplex K U,
          ∀ j : ℤ, a ≤ j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        ∀ y : (X.restrict U.isOpenEmbedding).carrier,
          ∃ V : Opens (X.restrict U.isOpenEmbedding).carrier, y ∈ V ∧
            IsDirectSummandOfFiniteFree
              (HomologicalComplex.opcycles
                (RingedSpace.restrictComplex P V) a)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfectComplex K := by
  refine AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_isPerfectComplex_restrict
    fun x ↦ ?_
  obtain ⟨U, hxU, P, hP, ⟨α, hα⟩, hshrink⟩ := h x
  refine ⟨U, hxU, isPerfectComplex_of_local_truncGE (X := X.restrict U.isOpenEmbedding)
    (RingedSpace.restrictComplex K U) a
    (fun i hi ↦ isZero_homology_restrictComplex K i (hK i hi)) fun y ↦ ?_⟩
  obtain ⟨V, hyV, hop⟩ := hshrink y
  let R := AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u}
    (X.restrict U.isOpenEmbedding) V
  exact ⟨V, hyV, _,
    AlgebraicGeometry.RingedSpace.isStrictlyPerfect_restrictComplex hP V, hop,
    (R.mapHomologicalComplex (ComplexShape.up ℤ)).map α, fun j hj ↦
      CategoryTheory.isIso_homologyMap_mapHomologicalComplex R α j
        (hα j hj)⟩

/-- The statement of `isPerfectComplex_of_local_truncGE_of_shrink` for the object of `D(O_X)` that
`K` represents. -/
theorem isPerfect_of_local_truncGE_of_shrink [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (a : ℤ)
    (hK : ∀ i : ℤ, i < a → IsZero (K.homology i))
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        (∃ α : P ⟶ RingedSpace.restrictComplex K U,
          ∀ j : ℤ, a ≤ j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        ∀ y : (X.restrict U.isOpenEmbedding).carrier,
          ∃ V : Opens (X.restrict U.isOpenEmbedding).carrier, y ∈ V ∧
            IsDirectSummandOfFiniteFree
              (HomologicalComplex.opcycles
                (RingedSpace.restrictComplex P V) a)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (DerivedCategory.Q.obj K) :=
  ⟨K, isPerfectComplex_of_local_truncGE_of_shrink K a hK h, ⟨Iso.refl _⟩⟩

/-- Let `E` be an object of `D(O_X)` without cohomology in degrees below `a`, represented by `K`. If
near every point there are a strictly perfect complex `P` whose opcycles in degree `a` are locally a
direct summand of a finite free module, and a map `P ⟶ K|_U` that is an isomorphism on cohomology in
degrees above `a - 1`, then `E` is perfect. -/
theorem isPerfect_of_local_approximation_of_opcycles [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (a : ℤ)
    (hE : ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E))
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (e : DerivedCategory.Q.obj K ≅ E)
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        (∃ α : P ⟶ RingedSpace.restrictComplex K U,
          ∀ j : ℤ, a - 1 < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        ∀ y : (X.restrict U.isOpenEmbedding).carrier,
          ∃ V : Opens (X.restrict U.isOpenEmbedding).carrier, y ∈ V ∧
            IsDirectSummandOfFiniteFree
              (HomologicalComplex.opcycles
                (RingedSpace.restrictComplex P V) a)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect E := by
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso e ?_
  refine isPerfect_of_local_truncGE_of_shrink K a (fun i hi ↦ ?_) ?_
  · refine IsZero.of_iso (hE i hi) (Iso.trans ?_
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso e))
    exact ((DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X) i).app K).symm
  · intro x
    obtain ⟨U, hxU, P, hP, ⟨α, hα⟩, hshrink⟩ := h x
    exact ⟨U, hxU, P, hP, ⟨α, fun j hj ↦ hα j (by lia)⟩, hshrink⟩

end DCAG.Cohomology.PerfectCanonicalTruncation

end
