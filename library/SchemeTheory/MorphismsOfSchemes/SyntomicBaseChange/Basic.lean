/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SyntomicBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.CommutativeAlgebra.SyntomicBaseChange.Algebra
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.MorphismsOfSchemes.SyntomicLocus.Basic

/-!
# The syntomic locus commutes with base change

## Main results

* `AlgebraicGeometry.isCompleteIntersectionFibreAt_baseChange_iff`: for `f` locally of finite type,
  the local ring of the fibre is a complete intersection at a point if and only if it is one after
  base change.
* `AlgebraicGeometry.syntomicLocus_eq_preimage`: for a flat morphism locally of finite presentation
  the syntomic locus of the base change is the preimage of the syntomic locus.

## References

* [Stacks Project, Tag 02V3](https://stacks.math.columbia.edu/tag/02V3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}}

/-- For affine opens `UT` over `US`, the prime at `t` lies over the prime at its image `s`. -/
private theorem liesOver_primeIdealOf_appLE_of_eq (g : S' ⟶ S) {US : S.Opens}
    (hUS : IsAffineOpen US) {UT : S'.Opens} (hUT : IsAffineOpen UT) (hUST : UT ≤ g ⁻¹ᵁ US)
    {t : S'} (ht : t ∈ UT) {s : S} (hs : s = g t) (hsUS : s ∈ US) :
    letI := (g.appLE US UT hUST).hom.toAlgebra
    (hUT.primeIdealOf ⟨t, ht⟩).asIdeal.LiesOver (hUS.primeIdealOf ⟨s, hsUS⟩).asIdeal := by
  subst hs
  exact liesOver_primeIdealOf_appLE g hUS hUT hUST ht

/-- The statement of `isCompleteIntersectionFibreAt_baseChange_iff` for given affine opens `UX` of
`X` and `UT` of `S'` over an affine open `US` of `S`. -/
private theorem isCompleteIntersectionFibreAt_baseChange_iff_of_affineOpens
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (hpb : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') {US : S.Opens} (hUS : IsAffineOpen US) {UX : X.Opens}
    (hUX : IsAffineOpen UX) (hUSX : UX ≤ f ⁻¹ᵁ US) {UT : S'.Opens} (hUT : IsAffineOpen UT)
    (hUST : UT ≤ g ⁻¹ᵁ US) (hxUX : g' x' ∈ UX) (hxUT : f' x' ∈ UT) :
    IsCompleteIntersectionFibreAt f' x' ↔ IsCompleteIntersectionFibreAt f (g' x') := by
  have hUY := IsAffineOpen.inf_preimage_of_isPullback hpb hUS hUX hUSX hUT hUST rfl
  have hxUY : x' ∈ g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT := ⟨hxUX, hxUT⟩
  have hUYX : g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT ≤ g' ⁻¹ᵁ UX := inf_le_left
  have hUYT : g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT ≤ f' ⁻¹ᵁ UT := inf_le_right
  let := (g.appLE US UT hUST).hom.toAlgebra
  let := (f.appLE US UX hUSX).hom.toAlgebra
  let := (f'.appLE UT _ hUYT).hom.toAlgebra
  let := (g'.appLE UX _ hUYX).hom.toAlgebra
  let : Algebra Γ(S, US) Γ(X', g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT) :=
    ((f'.appLE UT _ hUYT).hom.comp (g.appLE US UT hUST).hom).toAlgebra
  have hcomm : f.appLE US UX hUSX ≫ g'.appLE UX _ hUYX =
      g.appLE US UT hUST ≫ f'.appLE UT _ hUYT := by
    simp only [Scheme.Hom.appLE_comp_appLE, hpb.w]
  have : IsScalarTower Γ(S, US) Γ(S', UT) Γ(X', g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(S, US) Γ(X, UX) Γ(X', g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ UT) :=
    .of_algebraMap_eq fun s ↦ (congr($hcomm s)).symm
  have := algebra_isPushout_appLE_of_isPullback hpb hUS hUX hUSX hUT hUST rfl (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have : Algebra.FiniteType Γ(S, US) Γ(X, UX) := f.finiteType_appLE hUS hUX hUSX
  have := liesOver_primeIdealOf_appLE f hUS hUX hUSX hxUX
  have := liesOver_primeIdealOf_appLE f' hUT hUY hUYT hxUY
  have := liesOver_primeIdealOf_appLE g' hUX hUY hUYX hxUY
  have := liesOver_primeIdealOf_appLE_of_eq g hUS hUT hUST hxUT (s := f (g' x'))
    (congr($hpb.w x')) (hUSX hxUX)
  rw [isCompleteIntersectionFibreAt_iff_chart f' hUT hUY hUYT hxUY,
    isCompleteIntersectionFibreAt_iff_chart f hUS hUX hUSX hxUX]
  exact DCAG.SyntomicBaseChange.isCompleteIntersection_fiber_baseChange_iff _ _ _ _

/-- Let `f : X ⟶ S` be locally of finite type with base change `f' : X' ⟶ S'`, and let `x'` be a
point of `X'` with image `x` in `X`. The local ring of the fibre of `f'` at `x'` is a complete
intersection if and only if that of `f` at `x` is. -/
theorem isCompleteIntersectionFibreAt_baseChange_iff
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (hpb : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    IsCompleteIntersectionFibreAt f' x' ↔ IsCompleteIntersectionFibreAt f (g' x') := by
  have hw (y : X') : f (g' y) = g (f' y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpb.w]
  obtain ⟨-, ⟨US, hUS, rfl⟩, hsUS, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (g' x'))) isOpen_univ
  obtain ⟨-, ⟨UX, hUX, rfl⟩, hxUX, hUSX⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    hsUS (US.2.preimage f.continuous)
  have hsUS' : f' x' ∈ (g ⁻¹ᵁ US : Set S') := by
    change g (f' x') ∈ (US : Set S)
    exact hw x' ▸ hsUS
  obtain ⟨-, ⟨UT, hUT, rfl⟩, hxUT, hUST⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    hsUS' (US.2.preimage g.continuous)
  exact isCompleteIntersectionFibreAt_baseChange_iff_of_affineOpens g' f' f g hpb x' hUS hUX hUSX
    hUT hUST hxUX hxUT

/-- Let `f` be flat and locally of finite presentation, with base change `f'` along `g' : X' ⟶ X`.
The syntomic locus of `f'` is the preimage of that of `f` ([Stacks, Tag 02V3]). -/
@[stacks 02V3 "syntomic locus"]
theorem syntomicLocus_eq_preimage
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (hpb : IsPullback g' f' f g)
    [Flat f] [LocallyOfFinitePresentation f] :
    {x' : X' | IsSyntomicAt f' x'} = g' ⁻¹' {x : X | IsSyntomicAt f x} := by
  have : Flat f' := MorphismProperty.of_isPullback hpb ‹Flat f›
  have : LocallyOfFinitePresentation f' := MorphismProperty.of_isPullback hpb ‹_›
  ext x'
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    isSyntomicAt_iff_isCompleteIntersectionFibreAt f' x',
    isSyntomicAt_iff_isCompleteIntersectionFibreAt f (g' x')]
  exact isCompleteIntersectionFibreAt_baseChange_iff g' f' f g hpb x'

end AlgebraicGeometry
