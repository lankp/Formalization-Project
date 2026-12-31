/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso

/-!
# Cohomology over a field of the direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes over a field `k` and `G` a sheaf of modules on `Z`.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldPushforwardIsoOfIsClosedImmersion`: the isomorphism `Hⁿ(Z,
  G) ≅ Hⁿ(X, i_* G)` of vector spaces over `k`.
* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_pushforward_of_isFinite`: if `Z` is
  finite over `k` and `G` is coherent, these spaces are finite-dimensional.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- Let `i : Z ⟶ X` be a closed immersion of schemes over a field `k`.  The isomorphism `Hⁿ(Z, G) ≅
Hⁿ(X, i_* G)` of vector spaces over `k`. -/
noncomputable def cohomologyOverFieldPushforwardIsoOfIsClosedImmersion
    [IsClosedImmersion i] (f : X ⟶ Spec (.of k)) (G : Z.Modules) (n : ℕ) :
    cohomologyOverField k (i ≫ f) G n ≅
      cohomologyOverField k f ((Scheme.Modules.pushforward i).obj G) n :=
  ModuleCat.restrictScalarsComp'App
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
      (i.app (⊤ : X.Opens)).hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ f).appLE ⊤ ⊤ (by simp)).hom
      (by
        rw [← CommRingCat.hom_comp]
        refine congrArg CommRingCat.Hom.hom ?_
        rw [Category.assoc, Scheme.Hom.appLE_comp_top i f (by simp) (by simp)]
        rfl) _ ≪≫
    (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).mapIso
      (DCAG.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward i G n).symm

/-- If `Hⁿ(Z, G)` is finite-dimensional over `k`, then so is `Hⁿ(X, i_* G)`. -/
theorem finiteDimensional_cohomologyOverField_pushforward_of_isClosedImmersion
    [IsClosedImmersion i] (f : X ⟶ Spec (.of k)) (G : Z.Modules) (n : ℕ)
    (h : FiniteDimensional k (cohomologyOverField k (i ≫ f) G n)) :
    FiniteDimensional k (cohomologyOverField k f ((Scheme.Modules.pushforward i).obj G) n) :=
  Module.Finite.equiv
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f G n).toLinearEquiv

/-- **Stacks 02O6.** Let `i : Z ⟶ X` be a closed immersion with `Z` finite over `k` and `G` a
coherent module on `Z`.  Then every `Hⁿ(X, i_* G)` is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomologyOverField_pushforward_of_isFinite
    [IsClosedImmersion i] (f : X ⟶ Spec (.of k)) [IsFinite (i ≫ f)]
    (G : Z.Modules) [G.IsCoherent] (n : ℕ) :
    FiniteDimensional k (cohomologyOverField k f ((Scheme.Modules.pushforward i).obj G) n) :=
  finiteDimensional_cohomologyOverField_pushforward_of_isClosedImmersion k i f G n
    (finiteDimensional_cohomologyOverField_of_isFinite k (i ≫ f) G n)

end AlgebraicGeometry

end
