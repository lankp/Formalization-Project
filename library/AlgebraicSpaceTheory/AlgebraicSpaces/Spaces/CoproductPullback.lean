/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The base change of a coproduct of fppf sheaves

Coproducts of sheaves of sets on the big fppf site of `S` are universal: the base change of
a coproduct `∐ F i` along `A ⟶ ∐ F i` is the coproduct of the base changes.

## Main definitions

* `AlgebraicGeometry.Space.isColimitCofanMkPullback`

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Space

variable {I : Type v} [Small.{u} I]
  {Fᵢ : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {G : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- If `G` is the coproduct of the sheaves `F i` and `t : A ⟶ G`, then `A` is the coproduct of the
`F i ×[G] A`. -/
noncomputable def isColimitCofanMkPullback (ι : ∀ i, Fᵢ i ⟶ G)
    (hcoprod : IsColimit (Cofan.mk G ι))
    {A : Sheaf (BigFppfOver.topology B S hS) (Type u)} (t : A ⟶ G)
    [∀ i, HasPullback (ι i) t] :
    IsColimit (Cofan.mk A fun i ↦ pullback.snd (ι i) t) :=
  (Sheaf.nonempty_isColimit_cofanMk_of_isPullback _ ι hcoprod t _
    (fun i ↦ pullback.fst (ι i) t) fun i ↦ (IsPullback.of_hasPullback (ι i) t).flip).some

end Space

end AlgebraicGeometry
