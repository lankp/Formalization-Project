/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Open subspaces of a scheme and their sections

## Main results

* `AlgebraicGeometry.Space.mem_subspaceOfOpens_iff`,
  `AlgebraicGeometry.Space.mem_iff_of_isOpenSubspace`: a morphism of schemes `T ⟶ V` is a section of
  an open subspace of `V` if and only if it maps every point into the corresponding open subscheme.
* `AlgebraicGeometry.Space.finite_of_isFinite_yoneda_map`: a morphism of schemes is finite if the
  morphism of algebraic spaces is.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes is finite if the corresponding morphism of algebraic spaces is. -/
theorem finite_of_isFinite_yoneda_map {W V : BigFppfOver B S hS} (p : W ⟶ V)
    (h : IsFinite B S hS (yoneda.map p)) :
    _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) := by
  have hpre := presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS
    isZariskiLocalAtTarget_isFinite (isAlgebraicSpace_yoneda B S hS W)
    (isAlgebraicSpace_yoneda B S hS V) ((isFinite_iff_holdsOnAffineBaseChange _).1 h)
  exact (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@_root_.AlgebraicGeometry.IsFinite.{u}) p).1 hpre

/-- A morphism `T ⟶ V` is a section of the open subspace that an open subscheme `Q` of `V` defines
if and only if it maps every point into `Q`. -/
theorem mem_subspaceOfOpens_iff (V : BigFppfOver B S hS)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) {T : BigFppfOver B S hS} (x : T ⟶ V) :
    x ∈ (subspaceOfOpens B S hS V Q).obj (Opposite.op T) ↔
      ∀ y, ((BigFppfOver.toScheme B S hS).map x).base y ∈ Q := by
  have hx : (yonedaEquiv.symm x : yoneda.obj T ⟶ yoneda.obj V) = yoneda.map x :=
    yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map x).symm
  rw [subspaceOfOpens, mem_openSubspaceOfPoints_iff, hx]
  constructor
  · intro h y
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS T y
    have hmem := h ⟨w, rfl⟩
    rw [Set.mem_preimage, pointsToScheme_pointsMap_yoneda B S hS x w] at hmem
    exact hmem
  · rintro h z ⟨w, rfl⟩
    rw [Set.mem_preimage, pointsToScheme_pointsMap_yoneda B S hS x w]
    exact h _

/-- A morphism `T ⟶ V` is a section of an open subspace of `V` if and only if it maps every point
into the corresponding open subscheme. -/
theorem mem_iff_of_isOpenSubspace (V : BigFppfOver B S hS) (A : Subfunctor (yoneda.obj V))
    (hA : IsOpenSubspace B S hS A) {T : BigFppfOver B S hS} (x : T ⟶ V) :
    x ∈ A.obj (Opposite.op T) ↔
      ∀ y, ((BigFppfOver.toScheme B S hS).map x).base y ∈
        opensOfOpenSubspace B S hS V A hA := by
  rw [← mem_subspaceOfOpens_iff B S hS V (opensOfOpenSubspace B S hS V A hA) x,
    subspaceOfOpens_opensOfOpenSubspace B S hS V A hA]

end AlgebraicGeometry.Space
