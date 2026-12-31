/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertAbelMapDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, names, texts.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.Degree.Relative
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor

/-!
# The degree of the class of a Hilbert family

Let $X \to S$ be smooth of relative dimension one, and $D$ a Hilbert family of degree $d$ in $X$
over $T$ such that $X \times_S T \to T$ is proper with fibres of dimension at most one. The class of
$\mathcal{O}(D)$ has degree $d$ on every fibre.

## Main results

* `DCAG.Hilbert.HilbertFamily.relativeInvertibleDegreeHomAt_picardClass`: the degree of the class of
  a Hilbert family on a fibre.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} {X : Over S} [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}

/-- **The class of a Hilbert family of degree `d` has degree `d` on every fibre**, if `X ×_S T ⟶ T`
is proper with fibres of dimension at most one. -/
theorem HilbertFamily.relativeInvertibleDegreeHomAt_picardClass {T : Over S}
    (Z : HilbertFamily X T d) [hπ : IsProper ((Over.pullback T.hom).obj X).hom]
    (hdim : ∀ t : T.left,
      topologicalKrullDim ↥(((Over.pullback T.hom).obj X).hom.fiber t) ≤ 1) (t : T.left) :
    relativeInvertibleDegreeHomAt ((Over.pullback T.hom).obj X).hom hdim t Z.picardClass = d := by
  set g := residueFieldOverHom T t
  set π := ((Over.pullback T.hom).obj X).hom
  set π' := ((Over.pullback (residueFieldOver T t).hom).obj X).hom
  have hpb : IsPullback (familyBaseChangeMap X g) π' π (T.left.fromSpecResidueField t) :=
    isPullback_familyBaseChangeMap X g
  set c := hpb.isoPullback.hom
  have hc₁ : c ≫ π.fiberι t = familyBaseChangeMap X g := hpb.isoPullback_hom_fst
  have hc₂ : c ≫ π.fiberToSpecResidueField t = π' := hpb.isoPullback_hom_snd
  have : IsProper π' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsProper) hpb inferInstance
  have hdim' : topologicalKrullDim ((Over.pullback (residueFieldOver T t).hom).obj X).left ≤ 1 :=
    ((IsHomeomorph.topologicalKrullDim_eq c c.homeomorph.isHomeomorph).trans_le (hdim t))
  rw [relativeInvertibleDegreeHomAt_apply]
  refine (invertibleCurveDegreeHom_schemePullbackClass_of_isIso (T.left.residueField t) c hc₂
    (hf := π.isProper_fiberToSpecResidueField t) (hdim t) hdim' _).symm.trans ?_
  refine (congrArg (invertibleCurveDegreeHom (T.left.residueField t) π' hdim')
    (((DCAG.Picard.schemePullbackClass_comp _ _ _).trans
      (congrArg (fun φ ↦ DCAG.Picard.schemePullbackClass φ Z.picardClass) hc₁)).trans
        (HilbertFamily.picardClass_baseChange g Z))).trans ?_
  have := (baseChange X g Z).isFiniteLocallyFreeOfRank
  exact invertibleCurveDegreeHom_picardClass_of_isFiniteLocallyFreeOfRank
    (T.left.residueField t) π' hdim' (baseChange X g Z).ideal d

end DCAG.Hilbert

end
