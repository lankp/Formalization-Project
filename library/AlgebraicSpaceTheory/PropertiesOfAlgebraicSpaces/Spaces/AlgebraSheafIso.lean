/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraChartIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Isomorphisms of sheaves of algebras on an algebraic space

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_isIso_right`: a morphism of sheaves of algebras is
  an isomorphism if the morphism of sheaves of rings is.
* `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_bijective_right_app`: it is an isomorphism if it is
  bijective on the sections over every étale chart.
-/

public section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

namespace AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- A morphism of sheaves of algebras is an isomorphism if the underlying morphism of sheaves of
rings is. -/
theorem isIso_of_isIso_right {A C : AlgebraSheaf.{u, m} B S hS F hF} (φ : A ⟶ C)
    (h : IsIso φ.right) : IsIso φ := by
  refine ⟨⟨⟨inv φ.right, fun U r ↦ ?_⟩, ?_, ?_⟩⟩
  · have hid := congrArg (fun ψ : A.right ⟶ A.right ↦ ψ.hom.app U)
      (IsIso.hom_inv_id φ.right)
    rw [← φ.comm U r]
    exact ConcreteCategory.congr_hom hid (A.algebraMap U r)
  · exact Hom.ext (IsIso.hom_inv_id φ.right)
  · exact Hom.ext (IsIso.inv_hom_id φ.right)

/-- A morphism of sheaves of algebras is an isomorphism if it is bijective on the sections over
every étale chart. -/
theorem isIso_of_bijective_right_app {A C : AlgebraSheaf.{u, m} B S hS F hF} (φ : A ⟶ C)
    (h : ∀ U : (SmallEtale B S hS F)ᵒᵖ, Function.Bijective (φ.right.hom.app U).hom) :
    IsIso φ := by
  refine isIso_of_isIso_right φ ?_
  have : IsIso ((sheafToPresheaf (SmallEtale.topology B S hS F) CommRingCat.{m}).map φ.right) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h U)
  exact isIso_of_reflects_iso _ (sheafToPresheaf (SmallEtale.topology B S hS F) CommRingCat.{m})

end AlgebraSheaf

end AlgebraicGeometry.Space
