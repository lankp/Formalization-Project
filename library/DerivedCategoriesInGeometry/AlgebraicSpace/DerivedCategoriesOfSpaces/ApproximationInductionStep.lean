/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationInductionStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationFromATriangle

/-!
# Approximation by induction on the cohomological amplitude

Let `T` and `T'` be subsets of `|F|`, for an algebraic space `F`.  Approximation for objects `E` of
`D_QCoh(𝒪_F)` and the subset `T` follows by induction on the largest degree in which the
cohomology of `E` is not supported on `T'`.

## Main definitions

* `AlgebraicGeometry.Space.CohomologySupportedOnFrom`: `Hⁱ(E)` is supported on `T` for `i ≥ n`.
* `AlgebraicGeometry.Space.IsApproximationObject`: the objects for which approximation by perfect
  complexes is asked.

## Main results

* `AlgebraicGeometry.Space.cohomologySupportedOnFrom_compl_range_of_isZero`
* `AlgebraicGeometry.Space.approximationHolds_of_amplitudeInduction`
* `AlgebraicGeometry.Space.approximationByPerfectComplexes_of_amplitudeInduction`

## References

* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 08HJ](https://stacks.math.columbia.edu/tag/08HJ)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

section SupportedFrom

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The cohomology of `E` is supported on `T` from degree `n` on: `Hⁱ(E)` is supported on `T` for
each `i ≥ n`. -/
abbrev CohomologySupportedOnFrom (T : Set (points B S hS F)) (n : ℤ)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) : Prop :=
  ∀ i : ℤ, n ≤ i →
    supportOfSheaf B S hS F
      ((SheafOfModules.toSheaf
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E)) ⊆ T

variable {B S hS F hF}

/-- If the cohomology of `E` is supported on `T` from degree `n` on and `n ≤ n'`, then it is so from
degree `n'` on. -/
theorem CohomologySupportedOnFrom.mono_degree {T : Set (points B S hS F)} {n n' : ℤ}
    {E : DerivedCategory (Modules.{u, u} B S hS F hF)}
    (hE : CohomologySupportedOnFrom B S hS F hF T n E) (hn : n ≤ n') :
    CohomologySupportedOnFrom B S hS F hF T n' E :=
  fun i hi ↦ hE i (hn.trans hi)

end SupportedFrom

section Restriction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : Y ⟶ X` be étale.  If `Hⁱ(E)|_Y = 0` for each `i ≥ n`, then the cohomology of `E` is
supported on the complement of the image of `|Y|` from degree `n` on. -/
theorem cohomologySupportedOnFrom_compl_range_of_isZero
    {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom) (n : ℤ)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hzero : ∀ i : ℤ, n ≤ i → IsZero ((etaleModulePullback.{u, u} B S hS g hg).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E))) :
    CohomologySupportedOnFrom B S hS X.1 X.2
      (Set.range (pointsMap B S hS Y.1 g.hom))ᶜ n E := fun i hi ↦
  Set.subset_compl_iff_disjoint_right.2
    ((isZero_etaleModulePullback_iff_disjoint_supportOfSheaf B S hS g hg _).1 (hzero i hi))

end Restriction

section Induction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Let `T` and `T'` be subsets of `|F|`, `m` and `c` integers, and `Good` a predicate on
`D_QCoh(𝒪_F)`. Suppose that

1. approximation holds for `(T, E, m)` if `Good E` and `Hⁱ(E)` is supported on `T'` for `i > c`;
2. for `t > c`, each `E` with `Good E` and `Hⁱ(E)` supported on `T'` for `i > t` has a distinguished
  triangle `R ⟶ E ⟶ E' ⟶ R[1]` with `R` perfect and supported on `T`, `Good E'`, and `Hⁱ(E')`
  supported on `T'` for `i ≥ t`.

Then approximation holds for `(T, E, m)` if `Good E` and `Hⁱ(E)` is supported on `T'` for `i > t`,
for some integer `t`. -/
theorem approximationHolds_of_amplitudeInduction
    (T Tout : Set (points B S hS F)) (m c : ℤ)
    (Good : QuasicoherentDerivedCategory.{u, u} B S hS F hF → Prop)
    (hbase : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS F hF, Good E →
      CohomologySupportedOnFrom B S hS F hF Tout (c + 1) E.obj →
        ApproximationHolds B S hS F hF T E m)
    (hstep : ∀ (t : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF), c < t → Good E →
      CohomologySupportedOnFrom B S hS F hF Tout (t + 1) E.obj →
        ∃ (Tri : Triangle (DerivedCategory (Modules.{u, u} B S hS F hF)))
          (E' : QuasicoherentDerivedCategory.{u, u} B S hS F hF),
          Tri ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS F hF)) ∧
            (smallEtaleRingedSite B S hS F hF).IsPerfect Tri.obj₁ ∧
            CohomologySupportedOn B S hS F hF T Tri.obj₁ ∧
            E.obj = Tri.obj₂ ∧ E'.obj = Tri.obj₃ ∧ Good E' ∧
            CohomologySupportedOnFrom B S hS F hF Tout t E'.obj)
    (t : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF) (hGood : Good E)
    (hamp : CohomologySupportedOnFrom B S hS F hF Tout (t + 1) E.obj) :
    ApproximationHolds B S hS F hF T E m := by
  suffices H : ∀ k : ℕ, ∀ (t : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF),
      (t - c).toNat = k → Good E →
        CohomologySupportedOnFrom B S hS F hF Tout (t + 1) E.obj →
          ApproximationHolds B S hS F hF T E m from
    H _ t E rfl hGood hamp
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro t E hk hGood hamp
      rcases le_or_gt t c with hle | hlt
      · exact hbase E hGood (hamp.mono_degree (by lia))
      · obtain ⟨Tri, E', hTri, hperf, hsupp, hE, hE', hGood', hamp'⟩ := hstep t E hlt hGood hamp
        exact approximationHolds_of_distinguished B S hS F hF T m Tri hTri hperf hsupp E hE E'
          hE' (ih _ (by lia) (t - 1) E' rfl hGood' (hamp'.mono_degree (by lia)))

/-- The objects `E` of `D_QCoh(𝒪_F)` that are `(m - r)`-pseudo-coherent and whose cohomology is
supported on `T` from degree `m - r` on. -/
abbrev IsApproximationObject (T : Set (points B S hS F)) (r m : ℤ)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF) : Prop :=
  (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E.obj (m - r) ∧
    CohomologySupportedOnFrom B S hS F hF T (m - r) E.obj

/-- Let `T'` be a subset of `|F|`.  Suppose that each closed `T ⊆ |F|` whose open complement has
quasi-compact inclusion has integers `r` and `r'` such that, for the objects `E` of `D_QCoh(𝒪_F)`
that are `(m - r)`-pseudo-coherent with cohomology supported on `T` from degree `m - r` on,

1. approximation holds for `(T, E, m)` if `Hⁱ(E)` is supported on `T'` for `i > m - r'`;
2. if `Hⁱ(E)` is supported on `T'` for `i > t`, where `t > m - r'`, then there is a distinguished
  triangle `R ⟶ E ⟶ E' ⟶ R[1]` with `R` perfect and supported on `T`, `E'` again such an object, and
  `Hⁱ(E')` supported on `T'` for `i ≥ t`;
3. `Hⁱ(E)` is supported on `T'` for all large `i`.

Then approximation by perfect complexes holds on `F`. -/
theorem approximationByPerfectComplexes_of_amplitudeInduction (Tout : Set (points B S hS F))
    (h : letI : TopologicalSpace (points B S hS F) := pointTopology B S hS F
      ∀ (T : Set (points B S hS F)) (hT : IsClosed T),
        IsQuasiCompact B S hS
            ((openSubspacesOrderIso B S hS F hF).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι →
          ∃ r r' : ℤ,
            (∀ (m : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF),
                IsApproximationObject B S hS F hF T r m E →
                CohomologySupportedOnFrom B S hS F hF Tout (m - r' + 1) E.obj →
                  ApproximationHolds B S hS F hF T E m) ∧
            (∀ (m t : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF), m - r' < t →
                IsApproximationObject B S hS F hF T r m E →
                CohomologySupportedOnFrom B S hS F hF Tout (t + 1) E.obj →
                  ∃ (Tri : Triangle (DerivedCategory (Modules.{u, u} B S hS F hF)))
                    (E' : QuasicoherentDerivedCategory.{u, u} B S hS F hF),
                    Tri ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS F hF)) ∧
                      (smallEtaleRingedSite B S hS F hF).IsPerfect Tri.obj₁ ∧
                      CohomologySupportedOn B S hS F hF T Tri.obj₁ ∧
                      E.obj = Tri.obj₂ ∧ E'.obj = Tri.obj₃ ∧
                      IsApproximationObject B S hS F hF T r m E' ∧
                      CohomologySupportedOnFrom B S hS F hF Tout t E'.obj) ∧
            (∀ (m : ℤ) (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF),
                IsApproximationObject B S hS F hF T r m E →
                  ∃ t : ℤ, CohomologySupportedOnFrom B S hS F hF Tout (t + 1) E.obj)) :
    ApproximationByPerfectComplexes.{u, u} B S hS F hF := by
  intro T hT hTc
  obtain ⟨r, r', hbase, hstep, hbound⟩ := h T hT hTc
  refine ⟨r, fun E m hpcE hsuppE ↦ ?_⟩
  obtain ⟨t, hamp⟩ := hbound m E ⟨hpcE, hsuppE⟩
  exact approximationHolds_of_amplitudeInduction B S hS F hF T Tout m (m - r')
    (IsApproximationObject B S hS F hF T r m) (hbase m) (hstep m) t E ⟨hpcE, hsuppE⟩ hamp

end Induction

end AlgebraicGeometry.Space
