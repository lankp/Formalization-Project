/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.BaseRestriction
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.ProjImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion

/-!
# Points of a fibre that lie in an affine open

For a morphism $X \to S$ the condition that any $d$ points of a fibre lie in an affine open of $X$
is stable under restriction to an open of $S$, and is satisfied if $S$ is affine and $X$ is
projective over $S$.

## Main results

* `DCAG.Hilbert.exists_isAffineOpen_le_of_finite`: finitely many points of an open $W$ contained in
  an affine open lie in an affine open contained in $W$.
* `DCAG.Hilbert.baseRestrict_affineFibres`: the condition for $X \times_S V \to V$.
* `DCAG.Hilbert.exists_isAffineOpen_of_isProjectiveMorphism`: finitely many points of a scheme that
  is projective over an affine scheme lie in an affine open.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-- If finitely many points of a scheme lie in an open `W` contained in an affine open, then they
lie in an affine open contained in `W`. -/
theorem exists_isAffineOpen_le_of_finite {X : Scheme.{u}} {U W : X.Opens} (hU : IsAffineOpen U)
    (hWU : W ≤ U) {E : Set X} (hE : E.Finite) (hEW : E ⊆ W) :
    ∃ U' : X.Opens, IsAffineOpen U' ∧ E ⊆ U' ∧ U' ≤ W := by
  have : IsAffine U.toScheme := hU
  obtain ⟨U'', hU'', hEU''⟩ :=
    DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_immersion_affine
      (X.homOfLE hWU) (E := Subtype.val ⁻¹' E) (hE.preimage Subtype.val_injective.injOn)
  refine ⟨W.ι ''ᵁ U'', hU''.image_of_isOpenImmersion _, fun x hx ↦ ?_,
    Scheme.Opens.ι_image_le _ _⟩
  exact (Scheme.Opens.mem_ι_image_iff (x := ⟨x, hEW hx⟩)).mpr (hEU'' hx)

variable {S : Scheme.{u}}

/-- **If any `d` points of a fibre of `X ⟶ S` lie in an affine open of `X`, then the same is true
for `X ×_S V ⟶ V`**, where `V` is an open of `S`. -/
theorem baseRestrict_affineFibres (X : Over S) (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U)
    (V : S.Opens) (s : V.toScheme) (x : Fin d → (baseRestrict X V).left)
    (hx : ∀ i, (baseRestrict X V).hom (x i) = s) :
    ∃ U : (baseRestrict X V).left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  let p : (baseRestrict X V).left ⟶ X.left := pullback.fst X.hom V.ι
  have hp (i) : X.hom (p (x i)) = V.ι s := by
    rw [← hx i, ← Scheme.Hom.comp_apply, pullback.condition]
    exact Scheme.Hom.comp_apply _ _ _
  obtain ⟨U, hU, hxU⟩ := hX _ (fun i ↦ p (x i)) hp
  obtain ⟨U', hU', hEU', hU'W⟩ := exists_isAffineOpen_le_of_finite hU
    (inf_le_left : U ⊓ p.opensRange ≤ U) (Set.finite_range fun i ↦ p (x i))
    (Set.range_subset_iff.mpr fun i ↦ ⟨hxU i, ⟨x i, rfl⟩⟩)
  exact ⟨p ⁻¹ᵁ U', hU'.preimage_of_isOpenImmersion p (hU'W.trans inf_le_right),
    fun i ↦ hEU' ⟨i, rfl⟩⟩

/-- **Finitely many points of a scheme that is projective over an affine scheme lie in an affine
open.** -/
theorem exists_isAffineOpen_of_isProjectiveMorphism {X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (hf : IsProjectiveMorphism f) {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ U := by
  obtain ⟨n, i, hi, -⟩ := hf
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let q : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    i ≫ projectiveSpaceOver.toIntegralAtUniverse n S
  have : IsAffineHom q := by
    have := hi
    have : IsAffineHom (pullback.snd (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n))) :=
      isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
        (inferInstance : IsAffineHom (terminal.from S))
    exact inferInstanceAs (IsAffineHom (i ≫ pullback.snd _ _))
  obtain ⟨g, hg, hEg⟩ := DCAG.AmpleCluster.exists_isAffineOpen_basicOpen_of_finite
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (hE.image q)
  exact ⟨q ⁻¹ᵁ Proj.basicOpen _ g, hg.preimage q, fun x hx ↦ hEg ⟨x, hx, rfl⟩⟩

/-- If `X` is projective over an affine scheme `S`, then any `d` points of a fibre of `X ⟶ S` lie in
an affine open of `X`. -/
theorem affineFibres_of_isProjectiveMorphism [IsAffine S] (X : Over S)
    (hX : IsProjectiveMorphism X.hom) (d : ℕ) (s : S) (x : Fin d → X.left)
    (_hx : ∀ i, X.hom (x i) = s) : ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  obtain ⟨U, hU, hxU⟩ := exists_isAffineOpen_of_isProjectiveMorphism X.hom hX (Set.finite_range x)
  exact ⟨U, hU, fun i ↦ hxU ⟨i, rfl⟩⟩

end DCAG.Hilbert

end
