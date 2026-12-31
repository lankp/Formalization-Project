/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativeCurveDegree.lean
StacksFrontier/AlgebraicGeometry/Picard/RelativeCurveDegreeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Fiber.Proper
public import SchemeTheory.PicardSchemesOfCurves.Degree.Curve

/-!
# The degree on the fibres of a proper relative curve

Let $\pi \colon Y \to T$ be proper with fibres of dimension at most one. The degree of an invertible
module on the fibres is a homomorphism from $\operatorname{Pic}(Y)$ to the functions
$T \to \mathbb{Z}$.

## Main definitions

* `AlgebraicGeometry.relativeInvertibleDegreeHomAt`: the degree on the fibre over a point.
* `AlgebraicGeometry.relativeInvertibleDegreeHom`: the degree as a function on $T$.

## Main results

* `AlgebraicGeometry.relativeInvertibleDegreeHom_schemePullbackClass_of_isPullback`: it commutes
  with base change.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0B59](https://stacks.math.columbia.edu/tag/0B59)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section

variable {Y T : Scheme.{u}} (π : Y ⟶ T) [IsProper π]
  (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1)

/-- **The degree on the fibre over the point `t`**, as a homomorphism `Pic(Y) ⟶ ℤ`. -/
def relativeInvertibleDegreeHomAt (t : T) : DCAG.Picard.ofScheme Y →+ ℤ :=
  (invertibleCurveDegreeHom (T.residueField t) (π.fiberToSpecResidueField t) (hdim t)).comp
    (DCAG.Picard.schemePullbackClassHom (π.fiberι t))

/-- The degree of a class on the fibre over `t` is the degree of its restriction to the fibre. -/
theorem relativeInvertibleDegreeHomAt_apply (t : T) (x : DCAG.Picard.ofScheme Y) :
    relativeInvertibleDegreeHomAt π hdim t x =
      invertibleCurveDegreeHom (T.residueField t) (π.fiberToSpecResidueField t) (hdim t)
        (DCAG.Picard.schemePullbackClass (π.fiberι t) x) :=
  rfl

/-- **The degree on the fibres of a proper relative curve**, as a homomorphism from `Pic(Y)` to the
functions `T → ℤ`. -/
def relativeInvertibleDegreeHom : DCAG.Picard.ofScheme Y →+ (T → ℤ) :=
  AddMonoidHom.pi (relativeInvertibleDegreeHomAt π hdim)

/-- The value of the degree function at `t` is the degree on the fibre over `t`. -/
@[simp]
theorem relativeInvertibleDegreeHom_apply (x : DCAG.Picard.ofScheme Y) (t : T) :
    relativeInvertibleDegreeHom π hdim x t = relativeInvertibleDegreeHomAt π hdim t x :=
  rfl

end

/-! ### Base change -/

variable {Y T Y' T' : Scheme.{u}} {g' : Y' ⟶ Y} {π' : Y' ⟶ T'} {π : Y ⟶ T} {g : T' ⟶ T}

/-- **The degree on the fibres commutes with base change**: for a cartesian square `Y' = Y ×_T T'`
the pullback of a class of `Pic(Y)` to `Y'` has over `t'` the degree of the class over `g(t')`. -/
theorem relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (h : IsPullback g' π' π g) [IsProper π] [IsProper π']
    (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1)
    (hdim' : ∀ t' : T', topologicalKrullDim ↥(π'.fiber t') ≤ 1) (t' : T')
    (x : DCAG.Picard.ofScheme Y) :
    relativeInvertibleDegreeHomAt π' hdim' t' (DCAG.Picard.schemePullbackClass g' x) =
      relativeInvertibleDegreeHomAt π hdim (g t') x := by
  let : Algebra (T.residueField (g t')) (T'.residueField t') :=
    (g.residueFieldMap t').hom.toAlgebra
  have hι : π'.fiberι t' ≫ g' =
      pullback.map _ _ _ _ g' (Spec.map (g.residueFieldMap t')) g h.w.symm (by simp) ≫
        π.fiberι (g t') :=
    (pullback.lift_fst _ _ _).symm
  rw [relativeInvertibleDegreeHomAt_apply, relativeInvertibleDegreeHomAt_apply]
  refine (congrArg (invertibleCurveDegreeHom _ _ (hdim' t'))
    (((DCAG.Picard.schemePullbackClass_comp _ _ x).trans
      (congrArg (fun φ ↦ DCAG.Picard.schemePullbackClass φ x) hι)).trans
        (DCAG.Picard.schemePullbackClass_comp _ _ x).symm)).trans ?_
  exact invertibleCurveDegreeHom_schemePullbackClass_of_isPullback
    (T.residueField (g t')) (T'.residueField t')
    (isPullback_fiberToSpecResidueField_of_isPullback h t')
    (hf := π.isProper_fiberToSpecResidueField _) (hf' := π'.isProper_fiberToSpecResidueField t')
    (hdim (g t')) (hdim' t') _

/-- **The degree function commutes with base change**: for a cartesian square `Y' = Y ×_T T'` the
degree function of the pullback of a class to `Y'` is that of the class composed with
`g : T' ⟶ T`. -/
theorem relativeInvertibleDegreeHom_schemePullbackClass_of_isPullback
    (h : IsPullback g' π' π g) [IsProper π] [IsProper π']
    (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1)
    (hdim' : ∀ t' : T', topologicalKrullDim ↥(π'.fiber t') ≤ 1)
    (x : DCAG.Picard.ofScheme Y) :
    relativeInvertibleDegreeHom π' hdim' (DCAG.Picard.schemePullbackClass g' x) =
      relativeInvertibleDegreeHom π hdim x ∘ g :=
  funext fun t' ↦
    relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback h hdim hdim' t' x

end AlgebraicGeometry

end
