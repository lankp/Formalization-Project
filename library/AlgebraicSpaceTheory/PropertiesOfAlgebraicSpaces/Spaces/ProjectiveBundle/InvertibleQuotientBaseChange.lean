/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveBundle/InvertibleQuotientBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.SectionsInvertibleQuotients

/-!
# Base change of invertible quotients on algebraic spaces

Let `f : Y ⟶ X` be a morphism of algebraic spaces and `ℰ` an `𝒪_X`-module.  An invertible
quotient `q : ℰ ⟶ ℒ` pulls back to the invertible quotient `f^*q : f^*ℰ ⟶ f^*ℒ` of `f^*ℰ`: the
inverse image of an invertible module is invertible (Stacks 0B8P) and the inverse image is a
left adjoint (Stacks 03LU), hence preserves epimorphisms.  This file records that operation, its
transport along an identification `ℰ' ≅ f^*ℰ`, and its compatibility with identities and
composites on isomorphism classes.

## Main definitions

* `AlgebraicGeometry.Space.InvertibleQuotient.transport`: an invertible quotient of `ℰ` read as
  one of `ℰ'` along `ℰ' ≅ ℰ`.
* `AlgebraicGeometry.Space.InvertibleQuotient.pullback`: the pullback of an invertible quotient.
* `AlgebraicGeometry.Space.InvertibleQuotient.baseChange`: the pullback read along
  `ℰ' ≅ f^*ℰ`.
* `AlgebraicGeometry.Space.invertibleQuotientBaseChangeClass`: the same on isomorphism classes.

## References

* [Stacks Project, Tag 0B4I](https://stacks.math.columbia.edu/tag/0B4I)
* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace InvertibleQuotient

variable {X : AlgebraicSpaces B S hS} {E E' : Modules.{u, u} B S hS X.1 X.2}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search in the category of sheaves of modules on an algebraic space (the `Epi` field)
/-- An invertible quotient of `ℰ`, read as an invertible quotient of `ℰ'` along `ℰ' ≅ ℰ`. -/
def transport (e : E' ≅ E) (Q : InvertibleQuotient X E) : InvertibleQuotient X E' where
  L := Q.L
  invertible := Q.invertible
  q := e.hom ≫ Q.q
  epi := by have := Q.epi; infer_instance

/-- Transport along `e : ℰ' ≅ ℰ` preserves equivalence of invertible quotients. -/
theorem IsEquivalent.transport (e : E' ≅ E) {Q R : InvertibleQuotient X E}
    (h : Q.IsEquivalent R) : (Q.transport e).IsEquivalent (R.transport e) := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α, by simp [InvertibleQuotient.transport, ← hα]⟩

variable {Y : AlgebraicSpaces B S hS}

/-- **The pullback of an invertible quotient** `q : ℰ ⟶ ℒ` along `f : Y ⟶ X`:
`f^*q : f^*ℰ ⟶ f^*ℒ`. -/
def pullback (f : Y ⟶ X) (Q : InvertibleQuotient X E) :
    InvertibleQuotient Y ((modulePullback B S hS f).obj E) where
  L := (modulePullback B S hS f).obj Q.L
  invertible := modulePullbackInvertible f Q.L Q.invertible
  q := (modulePullback B S hS f).map Q.q
  epi := by
    have := Q.epi
    have : (modulePullback B S hS f).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (modulePullbackAdjunction B S hS f)
    infer_instance

/-- The pullback along `f : Y ⟶ X` preserves equivalence of invertible quotients. -/
theorem IsEquivalent.pullback (f : Y ⟶ X) {Q R : InvertibleQuotient X E}
    (h : Q.IsEquivalent R) : (Q.pullback f).IsEquivalent (R.pullback f) := by
  obtain ⟨α, hα⟩ := h
  exact ⟨(modulePullback B S hS f).mapIso α, by
    simp only [InvertibleQuotient.pullback, Functor.mapIso_hom, ← Functor.map_comp, hα]⟩

/-- **The base change of an invertible quotient** along `f : Y ⟶ X`, read along an
identification `ℰ' ≅ f^*ℰ` of the module on `Y`. -/
def baseChange (f : Y ⟶ X) {EY : Modules.{u, u} B S hS Y.1 Y.2}
    (e : EY ≅ (modulePullback B S hS f).obj E) (Q : InvertibleQuotient X E) :
    InvertibleQuotient Y EY :=
  (Q.pullback f).transport e

/-- The base change along `f : Y ⟶ X` preserves equivalence of invertible quotients. -/
theorem IsEquivalent.baseChange (f : Y ⟶ X) {EY : Modules.{u, u} B S hS Y.1 Y.2}
    (e : EY ≅ (modulePullback B S hS f).obj E) {Q R : InvertibleQuotient X E}
    (h : Q.IsEquivalent R) : (Q.baseChange f e).IsEquivalent (R.baseChange f e) :=
  (h.pullback f).transport e

end InvertibleQuotient

variable {X Y Z : AlgebraicSpaces B S hS} {E : Modules.{u, u} B S hS X.1 X.2}

/-- **The base change of isomorphism classes of invertible quotients** along `f : Y ⟶ X`, read
along an identification `ℰ' ≅ f^*ℰ`. -/
def invertibleQuotientBaseChangeClass (f : Y ⟶ X) {EY : Modules.{u, u} B S hS Y.1 Y.2}
    (e : EY ≅ (modulePullback B S hS f).obj E) :
    InvertibleQuotientClass X E → InvertibleQuotientClass Y EY :=
  Quotient.map (InvertibleQuotient.baseChange f e)
    fun _ _ h => InvertibleQuotient.IsEquivalent.baseChange f e h

/-- The base change of the isomorphism class of `Q` is the class of the base change of `Q`. -/
@[simp]
theorem invertibleQuotientBaseChangeClass_mk (f : Y ⟶ X) {EY : Modules.{u, u} B S hS Y.1 Y.2}
    (e : EY ≅ (modulePullback B S hS f).obj E) (Q : InvertibleQuotient X E) :
    invertibleQuotientBaseChangeClass f e (Quotient.mk _ Q) =
      Quotient.mk (invertibleQuotientSetoid Y EY) (Q.baseChange f e) :=
  rfl

end AlgebraicGeometry.Space

end
