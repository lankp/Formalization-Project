/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedEquivalenceBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFullyFaithful
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived equivalences from bimodules

Let `(A, d)` and `(B, d)` be differential graded algebras and `N` a differential graded
`(A, B)`-bimodule. If `N` is compact in `D(B, d)`, every object `X` with `Hom(N, X[n]) = 0` for all
`n` is zero, and the map `H^k(A) → Hom(N, N[k])` is bijective for every `k`, then
`- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is an equivalence.

By the first and the third condition the functor is fully faithful. It has the exact right adjoint
`RHom(N, -)`, whose kernel is zero by the second condition.

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorEquivalence`: the equivalence `D(A, d) ≌ D(B, d)` with
  quasi-inverse `RHom(N, -)`

## Main results

* `DifferentialGraded.Bimodule.isEquivalence_derivedTensorFunctor`: the functor `- ⊗_A^𝐋 N` is an
  equivalence
* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero`: weak
  generation by one object

## References

* [Stacks Project, Tag 09S7](https://stacks.math.columbia.edu/tag/09S7)
* [Stacks Project, Tag 09R9](https://stacks.math.columbia.edu/tag/09R9)
* [Stacks Project, Tag 09J1](https://stacks.math.columbia.edu/tag/09J1)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

/-- If every morphism `E' ⟶ X` vanishes and `E ≅ E'`, then every morphism `E ⟶ X` vanishes. -/
private theorem eq_zero_of_iso_of_forall_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {E E' X : C} (e : E ≅ E') (h : ∀ g : E' ⟶ X, g = 0) (f : E ⟶ X) : f = 0 := by
  rw [← e.hom_inv_id_assoc f, h (e.inv ≫ f), comp_zero]

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- An object `E` is a weak generator if and only if every object `K` with `Hom(E, K[n]) = 0` for
all `n : ℤ` is zero. -/
theorem isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero (E : C) :
    (ObjectProperty.singleton E).IsWeakTriangulatedGenerator ↔
      ∀ K : C, (∀ (n : ℤ) (f : E ⟶ K⟦n⟧), f = 0) → IsZero K := by
  rw [isWeakTriangulatedGenerator_iff]
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · by_contra hc
    obtain ⟨E', hE', n, f, hf⟩ := h K hc
    obtain rfl := (ObjectProperty.singleton_iff E E').1 hE'
    exact hf (hK n f)
  · refine ⟨E, (ObjectProperty.singleton_iff E E).2 rfl, ?_⟩
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hK (h K hc)

end CategoryTheory.ObjectProperty

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule CategoryTheory.ObjectProperty

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- If `RHom(N, X) = 0`, then every morphism to `X` from a shift of `N` is zero. -/
theorem rightOrthogonal_shiftClosure_of_isZero_derivedHom (N : Bimodule A B)
    {X : derivedCategory B}
    (hX : IsZero ((derivedHomData A B N.rightModule N.leftAction).functor.obj X)) :
    ((ObjectProperty.singleton ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj
      N.rightModule)).shiftClosure ℤ).rightOrthogonal X := by
  intro Y f hY
  obtain ⟨E, n, e, hE⟩ := hY
  obtain rfl := (ObjectProperty.singleton_iff _ E).1 hE
  exact eq_zero_of_iso_of_forall_eq_zero e
    (eq_zero_of_iso_of_forall_eq_zero (derivedTensorShiftRegularIso N n).symm fun g ↦
      ((derivedTensorFunctorAdjunction N).homEquiv _ X).injective
        (hX.eq_of_tgt _ _)) f

/-- Let `N` be a differential graded `(A, B)`-bimodule that is compact and a weak generator in
`D(B, d)`, and let `H^k(A) → Hom(N, N[k])` be bijective for every `k : ℤ`. Then
`- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is an equivalence. -/
theorem isEquivalence_derivedTensorFunctor_of_isWeakTriangulatedGenerator (N : Bimodule A B)
    [IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)]
    (h2 : (ObjectProperty.singleton ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj
      N.rightModule)).IsWeakTriangulatedGenerator)
    (h3 : ∀ k : ℤ, Function.Bijective (N.cohomologyEndomorphismComparison k)) :
    (derivedTensorFunctor N).IsEquivalence := by
  have hff := derivedTensorFunctorFullyFaithful N h3
  have _ : (derivedTensorFunctor N).Full := hff.full
  have _ : (derivedTensorFunctor N).Faithful := hff.faithful
  let adj := derivedTensorFunctorAdjunction N
  have : (derivedHomData A B N.rightModule N.leftAction).functor.Additive :=
    adj.right_adjoint_additive
  let _ : (derivedHomData A B N.rightModule N.leftAction).functor.CommShift ℤ :=
    adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : (derivedHomData A B N.rightModule N.leftAction).functor.IsTriangulated :=
    adj.isTriangulated_rightAdjoint
  exact isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero _ _ adj
    fun X hX ↦ h2 X (rightOrthogonal_shiftClosure_of_isZero_derivedHom N hX)

/-- Let `N` be a differential graded `(A, B)`-bimodule such that
1. `N` is compact in `D(B, d)`;
2. an object `X` of `D(B, d)` with `Hom(N, X[n]) = 0` for every `n : ℤ` is zero;
3. the map `H^k(A) → Hom(N, N[k])` in `D(B, d)` is bijective for every `k : ℤ`.

Then `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is an equivalence. -/
@[stacks 09S7 "the equivalence of triangulated categories, not the R-linearity of the functor"]
theorem isEquivalence_derivedTensorFunctor (N : Bimodule A B)
    [IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)]
    (h2 : ∀ X : derivedCategory B,
      (∀ (n : ℤ) (f : (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule ⟶
        X⟦n⟧), f = 0) → IsZero X)
    (h3 : ∀ k : ℤ, Function.Bijective (N.cohomologyEndomorphismComparison k)) :
    (derivedTensorFunctor N).IsEquivalence :=
  isEquivalence_derivedTensorFunctor_of_isWeakTriangulatedGenerator N
    ((isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero _).2 h2) h3

/-- Under the hypotheses of `isEquivalence_derivedTensorFunctor`, the functors `- ⊗_A^𝐋 N` and
`RHom(N, -)` with their adjunction are an equivalence `D(A, d) ≌ D(B, d)`. -/
@[stacks 09S7 "the equivalence, with RHom(N, -) as quasi-inverse; not the R-linearity"]
def derivedTensorEquivalence (N : Bimodule A B)
    [IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)]
    (h2 : ∀ X : derivedCategory B,
      (∀ (n : ℤ) (f : (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule ⟶
        X⟦n⟧), f = 0) → IsZero X)
    (h3 : ∀ k : ℤ, Function.Bijective (N.cohomologyEndomorphismComparison k)) :
    derivedCategory A ≌ derivedCategory B :=
  haveI : (derivedTensorFunctor N).IsEquivalence :=
    isEquivalence_derivedTensorFunctor N h2 h3
  haveI := isIso_unit_derivedTensorFunctor_adj_derivedHomFunctor N h3
  haveI : ∀ Y : derivedCategory B,
      IsIso ((derivedTensorFunctorAdjunction N).counit.app Y) := fun Y ↦
    (Adjunction.isIso_counit_app_iff_mem_essImage _).2
      ⟨(derivedTensorFunctor N).objPreimage Y,
        ⟨(derivedTensorFunctor N).objObjPreimageIso Y⟩⟩
  (derivedTensorFunctorAdjunction N).toEquivalence

end DifferentialGraded.Bimodule

end
