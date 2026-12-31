/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresConstantRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.CartierAffineLocal.Basic
public import SchemeTheory.MoreOnFlatness.Blowup.CartierComplement
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformProblem.Successive
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresAffineCase
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankStalkBasis

/-!
# Flattening for families with geometrically integral fibres: constant rank

## Main results

* `AlgebraicGeometry.FlatteningSituation.isSolvable_of_constantRank`: the flattening problem is
  solvable if `F` is finite locally free of a fixed rank near the generic points of the fibres over
  `U`.

## References

* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace FlatteningSituation

/-- The property of the flattening problem is local on the base. -/
theorem freeOnSurjectiveOpen_local (D : FlatteningSituation.{u})
    (E : StrictTransformProblem.{u}) (hEP : @E.P = @D.problem.P) {ι : Type} [Finite ι]
    (W : ι → E.S.Opens) (hW : ∀ i, IsCompact (W i : Set E.S))
    (hcover : (⋃ i, (W i : Set E.S)) = Set.univ)
    (h : ∀ i, (E.restrict (W i) (hW i)).P (E.restrict (W i) (hW i)).f
      (E.restrict (W i) (hW i)).F) :
    E.P E.f E.F := by
  have hE {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules) : E.P g G = FreeOnSurjectiveOpen g G :=
    congrFun (congrFun (congrFun (congrFun hEP Y) T) g) G
  rw [hE]
  exact freeOnSurjectiveOpen_of_cover E.f E.F W hcover fun i ↦ (hE _ _).mp (h i)

/-- Let `U` be the complement of the support of `J` and `V` an affine open on which `J` is generated
by `g`.  Then `U ∩ V` is the open of `V` where `g` is invertible. -/
private theorem preimage_eq_basicOpen_of_ideal_eq_span {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {U : Y.Opens} (hU : (J.support : Set Y) = (U : Set Y)ᶜ) (V : Y.affineOpens) (g : Γ(Y, V.1))
    (hg : J.ideal V = Ideal.span {g}) (hV : (⊤ : V.1.toScheme.Opens) ≤ V.1.ι ⁻¹ᵁ V.1) :
    V.1.ι ⁻¹ᵁ U = V.1.toScheme.basicOpen (V.1.ι.appLE V.1 ⊤ hV g) := by
  rw [Scheme.basicOpen_appLE, top_inf_eq]
  refine TopologicalSpace.Opens.ext (Set.ext fun v ↦ not_iff_not.mp ?_)
  have h := Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) (U := V) v.2
  rw [hg, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at h
  simp only [Set.mem_singleton_iff, forall_eq] at h
  exact (Set.ext_iff.mp hU _).symm.trans h

/-- If `F` is finite locally free of rank `r` near the points over `U` whose closure contains their
fibre, then the situation is solvable. -/
theorem isSolvable_of_constantRank (D : FlatteningSituation.{u}) (r : ℕ)
    (hr : ∀ x : D.X, D.f.base x ∈ D.U → D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} →
      FreeAtPointOfRank D.F x r) :
    D.IsSolvable := by
  obtain ⟨C, hC, hCU, hCE⟩ := exists_exceptionalIdeal_support_eq_compl D.U D.compact_U
  refine D.problem.isSolvable_of_transform C hC hCU (D.isSolvable_transform C hC hCU ?_)
  let D₁ := D.transform C hC hCU
  refine StrictTransformProblem.isSolvable_of_local D₁.problem
    (fun E hE ↦ D₁.freeOnSurjectiveOpen_local E (by rw [hE])) fun y ↦ ?_
  obtain ⟨V, hyV, g, -, hg⟩ :=
    DCAG.CartierAffineLocal.exists_affineOpen_nonZeroDivisor (exceptionalIdeal C) inferInstance y
  have hV := preimage_eq_basicOpen_of_ideal_eq_span _ hCE V g hg fun v _ ↦ v.2
  let D₂ := D₁.restrict V.1 V.2.isCompact
  have : IsAffine D₂.S := V.2
  refine ⟨V.1, V.2.isCompact, hyV, D₁.isSolvable_restrict V.1 V.2.isCompact
    (D₂.isSolvable_of_affine_of_basicOpen _ hV r fun x hx hgen ↦ ?_)⟩
  exact nonempty_basis_stalk_of_freeAtPointOfRank _ x r
    (D₁.freeAtPointOfRank_restrict V.1 V.2.isCompact r
      (D.freeAtPointOfRank_transform C hC hCU r hr) x (hV.ge hx) hgen)

end FlatteningSituation

end AlgebraicGeometry
