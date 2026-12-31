/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/AbelMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeDegree

/-!
# The Abel morphism of a relative curve

Let $f : X \to S$ be a smooth relative curve with a section $\sigma$, let $H$ represent the Hilbert
functor of degree $d$, and let $P$ be a group scheme over $S$ that represents the rigidified Picard
functor $\operatorname{Pic}_{X/S,\sigma}$. The Abel morphism $\gamma_d : H \to P$ sends a relative
effective divisor $D$ to the rigidified class of $\mathcal{O}(D)$.

## Main definitions

* `DCAG.RigidifiedPicard.abelMorphismFull`: the morphism $\gamma_d$.

## Main results

* `DCAG.RigidifiedPicard.homElt_comp_abelMorphismFull`: the value of $\gamma_d$ on a divisor.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S) [SmoothOfRelativeDimension 1 f]
  (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) {d : ℕ} {H : Over S}
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H d)

/-- The element of $\operatorname{Pic}_{X/S,\sigma}(T)$ of a morphism $m : T \to H$: the rigidified
class of $\mathcal{O}(D)$ for the divisor $D$ of $m$. -/
def abelElementFull {T : Over S} (m : T ⟶ H) : (functor f σ hσ ⋙ forget GrpCat).obj (op T) :=
  mkElt f σ hσ (chartClass f σ hσ 0 hH m) (schemePullbackClass_bcSection_chartClass f σ hσ 0 hH m)

/-- The class of `abelElementFull m` is the normalization of the Abel class of the divisor of
`m`. -/
theorem classOfElt_abelElementFull {T : Over S} (m : T ⟶ H) :
    classOfElt f σ hσ (abelElementFull f σ hσ hH m) =
      normalize f σ hσ T (abelClass f (hH.family m)) :=
  (classOfElt_mkElt f σ hσ _ _).trans (abelNormalized_zero f σ hσ _)

/-- The element of `a ≫ m` is the image of the element of `m` under the map along `a`. -/
theorem abelElementFull_comp {T T' : Over S} (a : T' ⟶ T) (m : T ⟶ H) :
    abelElementFull f σ hσ hH (a ≫ m) =
      (functor f σ hσ ⋙ forget GrpCat).map a.op (abelElementFull f σ hσ hH m) := by
  refine ext_functor f σ hσ ?_
  rw [functor_map_val, abelElementFull, abelElementFull, classOfElt_mkElt, classOfElt_mkElt,
    chartClass_comp]

variable (P : Grp (Over S)) (e : yonedaGrp.obj P ≅ functor f σ hσ)

/-- The Abel morphism $\gamma_d : H \to P$: the morphism of the rigidified class of
$\mathcal{O}(D)$ for the universal divisor $D$. -/
def abelMorphismFull : H ⟶ P.X :=
  eltHom f σ hσ P e (abelElementFull f σ hσ hH (𝟙 H))

/-- The element of $\gamma_d \circ m$ is the rigidified class of $\mathcal{O}(D)$ for the divisor
$D$ of $m : T \to H$. -/
theorem homElt_comp_abelMorphismFull {T : Over S} (m : T ⟶ H) :
    homElt f σ hσ P e (m ≫ abelMorphismFull f σ hσ hH P e) = abelElementFull f σ hσ hH m := by
  rw [homElt_comp, abelMorphismFull, homElt_eltHom, ← abelElementFull_comp, Category.comp_id]

end DCAG.RigidifiedPicard

end
