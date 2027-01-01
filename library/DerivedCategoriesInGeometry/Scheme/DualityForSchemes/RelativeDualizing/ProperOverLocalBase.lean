/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/ProperOverLocalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedStalksOfClosedPoints

/-!
# Upper shriek of a normalized dualizing complex over a local base

Let `S` be the spectrum of a Noetherian local ring `A` with normalized dualizing complex `ω`, and
let `f : X ⟶ S` be proper.  Let `L` be a complex on `X` that is, on every affine open, the upper
shriek of `ω`; this holds for `f^! ω` ([Stacks, Tag 0BV2]).  Then `L` is a dualizing complex and its
dimension function is zero at the closed points ([Stacks, Tag 0AWI]).

## Main definitions

* `DCAG.Duality.HasTopCharts`: the condition on `L`.

## Main results

* `DCAG.Duality.isDualizingComplex_of_isTildeModelOn_top`: dualizing complexes on an affine scheme.
* `DCAG.Duality.isDualizingComplex_of_hasTopCharts`: `L` is a dualizing complex.
* `DCAG.Duality.associatedShiftFunction_eq_zero_of_hasTopCharts`: its dimension function is zero at
  the closed points.
* `DCAG.Duality.vanishing_and_support_of_hasTopCharts`: the cohomology of `L` lies in the degrees
  from `-dim X` to `0`, the support of `H^i(L)` has dimension at most `-i`, and `H^{-dim X}(L)` has
  property `(S₂)` and is supported on the components of dimension `dim X`.

## References

* [Stacks Project, Tag 0AWI](https://stacks.math.columbia.edu/tag/0AWI)
* [Stacks Project, Tag 0AWN](https://stacks.math.columbia.edu/tag/0AWN)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance 10000] HasDerivedCategory.standard

universe w w' u

namespace DCAG.Duality

/-- The complex of sheaves of a dualizing complex over `Γ(S, ⊤)` on an affine scheme `S` is a
dualizing complex. -/
theorem isDualizingComplex_of_isTildeModelOn_top {S : Scheme.{u}} [IsAffine S]
    [IsLocallyNoetherian S] [HasDerivedCategory.{w} S.Modules] {K : DerivedCategory S.Modules}
    {ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤))}
    (hω : letI : IsNoetherianRing Γ(S, ⊤) :=
        IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
      Dualizing.IsDualizingComplex ω)
    (hmodel : IsTildeModelOnAnyModel K ⊤ (isAffineOpen_top S) ω) : IsDualizingComplex K :=
  let : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  isDualizingComplex_iff_exists_affineOpenCover.mpr
    ⟨PUnit, fun _ ↦ ⊤, fun _ ↦ isAffineOpen_top S, iSup_const,
      fun _ ↦ hasDualizingModelOn_of_isTildeModelOnAnyModel hω hmodel⟩

section LocalBase

variable {X S : Scheme.{u}} [IsAffine S] [IsLocallyNoetherian S] [IsNoetherianRing Γ(S, ⊤)]
  [IsLocalRing Γ(S, ⊤)]
  [IsLocallyNoetherian X] (f : X ⟶ S) [IsProper f]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} S.Modules]
  {L : DerivedCategory X.Modules}
  {ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤))}

omit [IsLocallyNoetherian S] [IsNoetherianRing Γ(S, ⊤)] [IsLocallyNoetherian X]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} S.Modules] in
/-- Let `S` be an affine scheme with local ring of global sections, and let `X` be proper over `S`.
A closed point of `X` lies over the closed point of `S`. -/
theorem primeIdealOf_eq_maximalIdeal_of_isClosed {x : X} (hx : IsClosed ({x} : Set X)) :
    ((isAffineOpen_top S).primeIdealOf ⟨f x, trivial⟩).asIdeal =
      IsLocalRing.maximalIdeal Γ(S, ⊤) := by
  have hcl : IsClosed ({f x} : Set S) := by simpa using f.isClosedMap _ hx
  exact IsLocalRing.eq_maximalIdeal
    (isMaximal_primeIdealOf_of_isClosed (isAffineOpen_top S) (x := f x) trivial hcl)

/-- On every affine open `U` of `X`, the complex `L` is the complex of sheaves of `φ^! ω`, for `φ :
Γ(S, ⊤) → Γ(X, U)` and every polynomial presentation of `φ`. -/
def HasTopCharts (f : X ⟶ S) (ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤)))
    (L : DerivedCategory X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U)
    (p : Dualizing.PolynomialPresentation (f.appLE ⊤ U (by simp)).hom),
    IsTildeModelOnAnyModel L U hU (p.upperShriekFunctor.{u, u}.obj ω)

omit [IsLocallyNoetherian S] [IsLocalRing Γ(S, ⊤)] [IsProper f]
  [HasDerivedCategory.{w'} S.Modules] in
/-- A complex that is on affine opens the upper shriek of a dualizing complex is a dualizing
complex. -/
theorem isDualizingComplex_of_hasTopCharts [LocallyOfFiniteType f]
    (hω : Dualizing.IsDualizingComplex ω) (hchart : HasTopCharts f ω L) :
    IsDualizingComplex L := by
  have hpt : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U),
      x ∈ U ∧ HasDualizingModelOn L U hU := fun x ↦ by
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by simp)
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    obtain ⟨p⟩ := Dualizing.nonempty_polynomialPresentation _
      (f.finiteType_appLE (isAffineOpen_top S) hU (by simp))
    exact ⟨U, hU, hxU, hasDualizingModelOn_of_isTildeModelOnAnyModel
      (Dualizing.PolynomialPresentation.upperShriekFunctor_isDualizingComplex p ω hω)
      (hchart U hU p)⟩
  choose U hU hxU hmod using hpt
  refine isDualizingComplex_iff_exists_affineOpenCover.mpr ⟨X, U, hU, ?_, hmod⟩
  exact top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩

omit [IsLocallyNoetherian S] [HasDerivedCategory.{w'} S.Modules] in
/-- If `L` is on affine opens the upper shriek of a normalized dualizing complex, the dimension
function of `L` is zero at the closed points. -/
theorem associatedShiftFunction_eq_zero_of_hasTopCharts [LocallyOfFiniteType f]
    (hω : Dualizing.IsNormalizedDualizingComplex.{u, u} ω) (hchart : HasTopCharts f ω L)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    associatedShiftFunction L x = 0 := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by simp)
  have hUV : U ≤ f ⁻¹ᵁ ⊤ := by simp
  obtain ⟨p⟩ := Dualizing.nonempty_polynomialPresentation _
    (f.finiteType_appLE (isAffineOpen_top S) hU hUV)
  refine associatedShiftFunction_eq_zero_of_isTildeModelOn_upperShriekFunctor hU p ω hω
    (hchart U hU p) hxU hx ?_
  exact (congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE ⊤ (isAffineOpen_top S) U hU hUV hxU)).trans
    (primeIdealOf_eq_maximalIdeal_of_isClosed f hx)

omit [IsLocallyNoetherian S] [HasDerivedCategory.{w'} S.Modules] in
/-- Let `L` be on affine opens the upper shriek of a normalized dualizing complex.  Then `L` has
cohomology only in the degrees from `-dim X` to `0`; the support of `H^i(L)` has dimension at most
`-i`; and `H^{-dim X}(L)` is coherent with property `(S₂)`, and its support is the union of the
irreducible components of dimension `dim X`. -/
@[stacks 0AWN]
theorem vanishing_and_support_of_hasTopCharts [AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType f] (hω : Dualizing.IsNormalizedDualizingComplex.{u, u} ω)
    (hchart : HasTopCharts f ω L) :
    (∀ i : ℤ, ¬ Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj L) →
      i ≤ 0 ∧ (((-i).toNat : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X) ∧
    (∀ i : ℤ, topologicalKrullDim (_root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules i).obj L)) ≤
      if i ≤ 0 then (((-i).toNat : ℕ) : WithBot ℕ∞) else ⊥) ∧
    ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj L).IsCoherent ∧
    SheafHasPropertySk X ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj L)
      2 ∧
    _root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj L) =
      ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} := by
  have hK := isDualizingComplex_of_hasTopCharts f hω.1 hchart
  have h0 := associatedShiftFunction_eq_zero_of_hasTopCharts f hω hchart
  obtain ⟨hcoh, hS2, hsupp⟩ := homology_natDim_of_associatedShiftFunction_eq_zero hK h0
  refine ⟨fun i hi ↦ ?_,
    topologicalKrullDim_supp_homology_le_of_associatedShiftFunction_eq_zero hK h0, hcoh, hS2,
    hsupp⟩
  have hmem := mem_Icc_of_not_isZero_homology_of_associatedShiftFunction_eq_zero hK h0 i hi
  have hX : Nonempty X := not_isEmpty_iff.mp fun _ ↦ hi (isZero_of_isEmpty _)
  rw [(hasNormalizedStalks_natDim hK h0).1]
  have h1 := hmem.1
  exact ⟨hmem.2, by exact_mod_cast (show (-i).toNat ≤ natDim X by lia)⟩

end LocalBase

end DCAG.Duality
