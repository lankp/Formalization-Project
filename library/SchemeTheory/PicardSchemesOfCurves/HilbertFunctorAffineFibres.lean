/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorBaseRestriction
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.ProjImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion

/-!
# The affine-open hypothesis of Stacks 0B9A

Proposition 0B9A of the Stacks project asks of a morphism `X ⟶ S` that any `d` points of a
fibre lie in an affine open of `X`. This file proves the facts about that hypothesis which the
proof of the proposition and its applications use.

* It passes to the restriction `X ×_S V ⟶ V` over an open `V ⊆ S`: the reduction to an affine
  base consumes it in this form.
* Its strengthening to `d + 1` points makes every degree-`d` family in an open of `X` closed in
  `X ×_S T`, which is the footnote to the source's proof.
* It holds for a projective morphism to an affine scheme, in particular for a projective scheme
  over a field (Stacks 0B9B, case (4), over an affine base): any finitely many points of such a
  scheme lie in an affine open.

## Main results

* `DCAG.Hilbert.exists_isAffineOpen_le_of_finite` — finitely many points of an open `W`
  contained in an affine open lie in an affine open contained in `W`.
* `DCAG.Hilbert.baseRestrict_affineFibres` — the hypothesis of 0B9A for `X ⟶ S` implies it for
  `X ×_S V ⟶ V`.
* `DCAG.Hilbert.exists_isAffineOpen_of_isProjectiveMorphism` — finitely many points of a
  scheme projective over an affine scheme lie in an affine open.

## Implementation notes

Points of a fibre are a `Fin d`-indexed family with a common image in the base, the form in
which `DCAG.Hilbert.exists_isAffineOpen_supportedIn_of_specField` consumes the hypothesis.

The projective case uses graded prime avoidance on the integral model `Proj ℤ[T₀, …, Tₙ]`:
the images of the points lie in one affine `D₊(g)`
(`DCAG.AmpleCluster.exists_isAffineOpen_basicOpen_of_finite`), and its preimage in `X` is
affine, because `X ⟶ ℙⁿ_S ⟶ Proj ℤ[T₀, …, Tₙ]` is an affine morphism when `S` is affine.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-- Finitely many points of an open `W` of a scheme, contained in an affine open `U`, lie in an
affine open contained in `W`: an open subscheme of an affine scheme is quasi-affine. -/
theorem exists_isAffineOpen_le_of_finite {X : Scheme.{u}} {U W : X.Opens} (hU : IsAffineOpen U)
    (hWU : W ≤ U) {E : Set X} (hE : E.Finite) (hEW : E ⊆ W) :
    ∃ U' : X.Opens, IsAffineOpen U' ∧ E ⊆ U' ∧ U' ≤ W := by
  have : IsAffine U.toScheme := hU
  obtain ⟨U'', hU'', hEU''⟩ :=
    DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_immersion_affine
      (X.homOfLE hWU) (E := Subtype.val ⁻¹' E) (hE.preimage Subtype.val_injective.injOn)
  refine ⟨W.ι ''ᵁ U'', hU''.image_of_isOpenImmersion _, fun x hx => ?_,
    Scheme.Opens.ι_image_le _ _⟩
  exact (Scheme.Opens.mem_ι_image_iff (x := ⟨x, hEW hx⟩)).mpr (hEU'' hx)

variable {S : Scheme.{u}}

/-- **The hypothesis of Stacks 0B9A passes to an open of the base.** If any `d` points of a fibre
of `X ⟶ S` lie in an affine open of `X`, then any `d` points of a fibre of `X ×_S V ⟶ V` lie in
an affine open of `X ×_S V`. -/
theorem baseRestrict_affineFibres (X : Over S) (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U)
    (V : S.Opens) (s : V.toScheme) (x : Fin d → (baseRestrict X V).left)
    (hx : ∀ i, (baseRestrict X V).hom (x i) = s) :
    ∃ U : (baseRestrict X V).left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  let p : (baseRestrict X V).left ⟶ X.left := pullback.fst X.hom V.ι
  have hp : ∀ i, X.hom (p (x i)) = V.ι s := fun i => by
    rw [← hx i, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rfl
  obtain ⟨U, hU, hxU⟩ := hX _ (fun i => p (x i)) hp
  obtain ⟨U', hU', hEU', hU'W⟩ := exists_isAffineOpen_le_of_finite hU
    (inf_le_left : U ⊓ p.opensRange ≤ U) (Set.finite_range fun i => p (x i))
    (Set.range_subset_iff.mpr fun i => ⟨hxU i, ⟨x i, rfl⟩⟩)
  exact ⟨p ⁻¹ᵁ U', hU'.preimage_of_isOpenImmersion p (hU'W.trans inf_le_right),
    fun i => hEU' ⟨i, rfl⟩⟩

/-- **Finitely many points of a scheme projective over an affine scheme lie in an affine open.**
Let `f : X ⟶ S` be a projective morphism with `S` affine. The images of the points in the
integral model `Proj ℤ[T₀, …, Tₙ]` of projective space lie in one affine `D₊(g)` by graded prime
avoidance, and the preimage of `D₊(g)` in `X` is affine. -/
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
  exact ⟨q ⁻¹ᵁ Proj.basicOpen _ g, hg.preimage q, fun x hx => hEg ⟨x, hx, rfl⟩⟩

/-- **The hypothesis of Stacks 0B9A for a projective morphism to an affine scheme**, in
particular for a projective scheme over a field: any `d` points of `X` lie in an affine open. -/
theorem affineFibres_of_isProjectiveMorphism [IsAffine S] (X : Over S)
    (hX : IsProjectiveMorphism X.hom) (d : ℕ) (s : S) (x : Fin d → X.left)
    (_hx : ∀ i, X.hom (x i) = s) : ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  obtain ⟨U, hU, hxU⟩ := exists_isAffineOpen_of_isProjectiveMorphism X.hom hX (Set.finite_range x)
  exact ⟨U, hU, fun i => hxU ⟨i, rfl⟩⟩

end DCAG.Hilbert

end
