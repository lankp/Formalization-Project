/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsInvertibleQuotients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# Invertible quotients of a module on an algebraic space

Let `X` be an algebraic space and `E` a module on it.  An invertible quotient of `E` is an
epimorphism of `E` onto an invertible module.  Two invertible quotients are equivalent if an
isomorphism of their targets carries one to the other.

## Main definitions

* `AlgebraicGeometry.Space.InvertibleQuotient`: the invertible quotients of `E`.
* `AlgebraicGeometry.Space.InvertibleQuotientClass`: their isomorphism classes.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 0B4I](https://stacks.math.columbia.edu/tag/0B4I)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An invertible quotient of a module `E` on an algebraic space `X`: an epimorphism of `E` onto an
invertible module. -/
structure InvertibleQuotient (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) where
  /-- The invertible module the quotient maps onto. -/
  L : Modules.{u, u} B S hS X.1 X.2
  /-- It is invertible. -/
  invertible : IsInvertibleModule X L
  /-- The quotient map. -/
  q : E ⟶ L
  /-- It is surjective. -/
  epi : Epi q

namespace InvertibleQuotient

variable {X : AlgebraicSpaces B S hS} {E : Modules.{u, u} B S hS X.1 X.2}

/-- Two invertible quotients of `E` are equivalent if an isomorphism of their targets carries the
first quotient map to the second. -/
def IsEquivalent (Q R : InvertibleQuotient X E) : Prop :=
  ∃ α : Q.L ≅ R.L, Q.q ≫ α.hom = R.q

/-- An invertible quotient is equivalent to itself. -/
theorem IsEquivalent.refl (Q : InvertibleQuotient X E) : Q.IsEquivalent Q :=
  ⟨Iso.refl _, by simp⟩

/-- If `Q` is equivalent to `R`, then `R` is equivalent to `Q`. -/
theorem IsEquivalent.symm {Q R : InvertibleQuotient X E} (h : Q.IsEquivalent R) :
    R.IsEquivalent Q := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α.symm, by rw [Iso.symm_hom, ← hα, Category.assoc, α.hom_inv_id, Category.comp_id]⟩

/-- If `Q` is equivalent to `R` and `R` to `T`, then `Q` is equivalent to `T`. -/
theorem IsEquivalent.trans {Q R T : InvertibleQuotient X E} (h : Q.IsEquivalent R)
    (h' : R.IsEquivalent T) : Q.IsEquivalent T := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨α ≪≫ β, by rw [Iso.trans_hom, ← Category.assoc, hα, hβ]⟩

end InvertibleQuotient

/-- Equivalence of invertible quotients is an equivalence relation. -/
def invertibleQuotientSetoid (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) : Setoid (InvertibleQuotient X E) where
  r := InvertibleQuotient.IsEquivalent
  iseqv :=
    ⟨InvertibleQuotient.IsEquivalent.refl, InvertibleQuotient.IsEquivalent.symm,
      InvertibleQuotient.IsEquivalent.trans⟩

/-- The isomorphism classes of invertible quotients of `E`. -/
abbrev InvertibleQuotientClass (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) :=
  Quotient (invertibleQuotientSetoid X E)

end AlgebraicGeometry.Space

end
