/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.RightAdjoint.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
public import Preliminaries.Tags.Attribute

/-!
# The definitions of the base change morphisms on `D_qc`

The morphisms of [GL26, Section 7.2] for a commutative square `p' ≫ q = q' ≫ p` of quasi-compact
quasi-separated algebraic spaces, `p : X ⟶ Z`, `q : Z' ⟶ Z`, `p' : X' ⟶ Z'`, `q' : X' ⟶ X`, as
natural transformations of functors on `D_qc`.  This file holds definitions only; their API is in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/BaseChangeMorphisms.lean`, which imports it.

## Main definitions

* `DCAG.Mates.upperTimes`, `DCAG.Mates.upperTimesAdj`: the right adjoint
  `f^×` of `Rf_*` for a morphism of `Sp`, and the adjunction.
* `DCAG.Mates.lamQc`, `DCAG.Mates.rhoQc`: the pseudofunctoriality
  isomorphisms `λ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and `ρ : Rp_* Rq'_* ≅ Rq_* Rp'_*`.
* `DCAG.Mates.thetaQc`: the `^*`-`_*` base change morphism `ϑ`.
* `DCAG.Mates.xiQc`: the `_*`-`^×` base change morphism `ξ`.
* `DCAG.Mates.betaQc`: the `^*`-`^×` base change morphism `β`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Section 7.2.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `f^× : D_qc(Y) ⥤ D_qc(X)` for a morphism `f : X ⟶ Y` of `Sp` (`Duality.upperTimes`,
Stacks 0E55). -/
abbrev upperTimes {X Y : Sp B S hS} (f : X ⟶ Y) :
    (Dqc Y.obj).FullSubcategory ⥤ (Dqc X.obj).FullSubcategory :=
  Duality.upperTimes f.hom ⟨X.property.1, X.property.2, Y.property.2,
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.obj.2 Y.property.2
      X.property.1 f.hom.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal X.obj.2
      X.property.2
      f.hom.hom⟩

/-- The adjunction `Rf_* ⊣ f^×` on `D_qc` for a morphism of `Sp` (`Duality.upperTimesAdj`, Stacks
0E55). -/
def upperTimesAdj {X Y : Sp B S hS} (f : X ⟶ Y) : pushSp f ⊣ upperTimes f :=
  Duality.upperTimesAdj f.hom _

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The pseudofunctoriality isomorphism `λ : L(p')^* Lq^* ≅ L(q')^* Lp^*` of a commutative square
(`lem:pseudofunctoriality_isos_are_conjugate`): the composite
`L(p')^* Lq^* ≅ L(p' ≫ q)^* = L(q' ≫ p)^* ≅ L(q')^* Lp^*` (Stacks 0D6D). -/
def lamQc (sq : CommSq p' q' q p) :
    pullQc q.hom ⋙ pullQc p'.hom ≅ pullQc p.hom ⋙ pullQc q'.hom :=
  (pullCompQc p' q).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ pullCompQc q' p

/-- The pseudofunctoriality isomorphism `ρ : Rp_* Rq'_* ≅ Rq_* Rp'_*` of a commutative square
(`lem:pseudofunctoriality_isos_are_conjugate`): the composite
`Rp_* Rq'_* ≅ R(q' ≫ p)_* = R(p' ≫ q)_* ≅ Rq_* Rp'_*` (Stacks 0D6E). -/
def rhoQc (sq : CommSq p' q' q p) : pushSp q' ⋙ pushSp p ≅ pushSp p' ⋙ pushSp q :=
  (pushCompQc q' p).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ pushCompQc p' q

/-- The **`^*`-`_*` base change morphism** `ϑ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of a commutative square,
by description (2) of Lemma-Definition 7.13 (`def:upper_star_lower_star_bc`): the right mate of `λ`
with respect to `L(p')^* ⊣ Rp'_*` and `Lp^* ⊣ Rp_*`. -/
def thetaQc (sq : CommSq p' q' q p) : pushSp p ⋙ pullQc q.hom ⟶ pullQc q'.hom ⋙ pushSp p' :=
  mateEquiv (adjQc p) (adjQc p') (lamQc sq).hom

/-- The **`_*`-`^×` base change morphism** `ξ : Rq'_* (p')^× ⟶ p^× Rq_*` of a commutative square
(Definition 7.14, `def:lower_star_upper_cross_bc`): the right conjugate of `ϑ`, with respect to the
composite adjunctions `Lq^* Rp_* ⊣ p^× Rq_*` and `Rp'_* L(q')^* ⊣ Rq'_* (p')^×`.

Source statement: The \textbf{$_\ast$-$^\times$ base change morphism} \begin{equation}
\xi_\square\colon \mathbf{R}q^\prime_\ast(p^\prime)^\times \to p^\times\mathbf{R}q_\ast
\end{equation} is the right conjugate of $\vartheta_\square$. -/
@[paper GL26 "def:lower_star_upper_cross_bc"]
def xiQc (sq : CommSq p' q' q p) : upperTimes p' ⋙ pushSp q' ⟶ pushSp q ⋙ upperTimes p :=
  conjugateEquiv ((adjQc q').comp (upperTimesAdj p')) ((upperTimesAdj p).comp (adjQc q))
    (thetaQc sq)

/-- The **`^*`-`^×` base change morphism** `β : L(q')^* p^× ⟶ (p')^× Lq^*` of a commutative square
whose `ϑ` is an isomorphism, by description (1) of Lemma-Definition 7.15
(`def:upper_star_upper_cross_bc`): the right mate of `ϑ⁻¹` with respect to `Rp_* ⊣ p^×` and
`Rp'_* ⊣ (p')^×`.  This is the definition of [Bergh–Schnürer, Example 4.4] (Remark 7.16). -/
def betaQc (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    upperTimes p ⋙ pullQc q'.hom ⟶ pullQc q.hom ⋙ upperTimes p' :=
  mateEquiv (upperTimesAdj p) (upperTimesAdj p') (inv (thetaQc sq))

end DCAG.Mates
