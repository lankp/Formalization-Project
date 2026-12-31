/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SeparatedFiniteTypeNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeCategory
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Schemes of finite type over a Noetherian base

A scheme separated and of finite type over `S` is locally Noetherian, quasi-compact or
quasi-separated if `S` is.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace FTS

variable {S : Scheme.{u}}

/-- An object of `FTS S` is locally Noetherian if `S` is. -/
instance isLocallyNoetherian [IsLocallyNoetherian S] (X : FTS S) :
    IsLocallyNoetherian X.left := by
  have : IsLocallyNoetherian ((Functor.fromPUnit S).obj X.right) :=
    (inferInstance : IsLocallyNoetherian S)
  exact LocallyOfFiniteType.isLocallyNoetherian X.hom

/-- An object of `FTS S` is quasi-compact if `S` is. -/
instance compactSpace [CompactSpace S] (X : FTS S) : CompactSpace X.left := by
  have : CompactSpace ((Functor.fromPUnit S).obj X.right) :=
    (inferInstance : CompactSpace S)
  exact QuasiCompact.compactSpace_of_compactSpace X.hom

/-- An object of `FTS S` is quasi-separated if `S` is. -/
instance quasiSeparatedSpace [QuasiSeparatedSpace S] (X : FTS S) :
    QuasiSeparatedSpace X.left := by
  have : QuasiSeparatedSpace ((Functor.fromPUnit S).obj X.right) :=
    (inferInstance : QuasiSeparatedSpace S)
  exact quasiSeparatedSpace_of_quasiSeparated X.hom

end FTS

end AlgebraicGeometry
