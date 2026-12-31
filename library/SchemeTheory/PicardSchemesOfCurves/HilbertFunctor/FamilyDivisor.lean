/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertAbelMap.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFamilyDivisor.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFamilyPicardClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one; one definition
of the class; names, texts, proofs.
-/
module

public import SchemeTheory.Divisors.DivisorPicardClassPullback
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve

/-!
# The divisor of a Hilbert family on a smooth relative curve

Let $X \to S$ be smooth of relative dimension one and $T$ a scheme over $S$. A Hilbert family $D$ of
degree $d$ in $X$ over $T$ is a relative effective Cartier divisor on $X \times_S T$ over $T$. It
has an invertible sheaf $\mathcal{O}(D)$ with a class in $\mathrm{Pic}(X \times_S T)$, which is
compatible with base change. The map $D \mapsto [\mathcal{O}(D)]$ is the Abel map.

## Main definitions

* `DCAG.Hilbert.HilbertFamily.picardClass`: the class of $\mathcal{O}(D)$.

## Main results

* `DCAG.Hilbert.HilbertFamily.isRelativeEffectiveCartierDivisor`: a Hilbert family is a relative
  effective Cartier divisor.
* `DCAG.Hilbert.HilbertFamily.picardClass_baseChange`: the class of $\mathcal{O}(D)$ is compatible
  with base change.

## References

* [Stacks Project, Tag 0B9C](https://stacks.math.columbia.edu/tag/0B9C)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
* [Stacks Project, Tag 0C4U](https://stacks.math.columbia.edu/tag/0C4U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- If `g : Y ⟶ S` is smooth of relative dimension `n`, then so is the structure morphism of
`Over.mk g`. -/
instance smoothOfRelativeDimension_overMk_hom {S Y : Scheme.{u}} {g : Y ⟶ S} {n : ℕ}
    [SmoothOfRelativeDimension n g] : SmoothOfRelativeDimension n (Over.mk g).hom :=
  inferInstanceAs (SmoothOfRelativeDimension n g)

end AlgebraicGeometry

namespace DCAG.Hilbert

/-- If `X ⟶ S` is smooth of relative dimension `n`, then so is `X ×_S T ⟶ T`. -/
instance smoothOfRelativeDimension_pullback_obj_hom {S : Scheme.{u}} (X T : Over S) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] :
    SmoothOfRelativeDimension n ((Over.pullback T.hom).obj X).hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
    (IsPullback.of_hasPullback X.hom T.hom) inferInstance

namespace HilbertFamily

variable {S : Scheme.{u}} {X T : Over S} [SmoothOfRelativeDimension 1 X.hom] {d : ℕ}

/-- **A Hilbert family on a smooth relative curve is a relative effective Cartier divisor**
[Stacks, Section 0B9C]. -/
@[stacks 0B9C "a Hilbert family is a relative effective Cartier divisor"]
theorem isRelativeEffectiveCartierDivisor (Z : HilbertFamily X T d) :
    DCAG.Divisors.IsRelativeEffectiveCartierDivisor
      ((Over.pullback T.hom).obj X).hom Z.ideal :=
  have := Z.isFiniteLocallyFreeOfRank
  have := DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (Z.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) d
  isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree _ _

/-- A Hilbert family on a smooth relative curve is an effective Cartier divisor. -/
instance isEffectiveCartierDivisor (Z : HilbertFamily X T d) :
    DCAG.Divisors.IsEffectiveCartierDivisor Z.ideal :=
  Z.isRelativeEffectiveCartierDivisor.1

/-- **The class of `𝒪(D)` in `Pic(X ×_S T)`** for a Hilbert family `D`: the value of the Abel map.
-/
def picardClass (D : HilbertFamily X T d) :
    DCAG.Picard.ofScheme ((Over.pullback T.hom).obj X).left :=
  DCAG.Divisors.picardClass D.ideal

/-- The class of a Hilbert family is that of its ideal sheaf, an effective Cartier divisor. -/
theorem picardClass_eq (D : HilbertFamily X T d)
    (h : DCAG.Divisors.IsEffectiveCartierDivisor D.ideal) :
    D.picardClass = @DCAG.Divisors.picardClass _ D.ideal h :=
  rfl

/-- If the ideal sheaf of `D'` is the inverse image of that of `D` under `X ×_S T' ⟶ X ×_S T`, then
the class of `D'` is the inverse image of that of `D`. -/
theorem schemePullbackClass_picardClass {T' : Over S} (D : HilbertFamily X T d)
    (D' : HilbertFamily X T' d)
    (g : ((Over.pullback T'.hom).obj X).left ⟶ ((Over.pullback T.hom).obj X).left)
    (h : D'.ideal = D.ideal.comap g) :
    DCAG.Picard.schemePullbackClass g D.picardClass = D'.picardClass := by
  have hpd : DCAG.Divisors.IsPullbackDefined g D.ideal := by
    have := D'.isEffectiveCartierDivisor
    rwa [h] at this
  exact (DCAG.Divisors.schemePullbackClass_picardClass g D.ideal).trans
    (@DCAG.Divisors.picardClass_congr _ _ _ h.symm hpd _)

/-- **The class of a Hilbert family is compatible with base change.** -/
theorem picardClass_baseChange {T' T : Over S} (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    DCAG.Picard.schemePullbackClass (familyBaseChangeMap X g) Z.picardClass =
      (baseChange X g Z).picardClass :=
  schemePullbackClass_picardClass _ _ _ (baseChange_ideal X g Z)

end HilbertFamily

end DCAG.Hilbert

end
