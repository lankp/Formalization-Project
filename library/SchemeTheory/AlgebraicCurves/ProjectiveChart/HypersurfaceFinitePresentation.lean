/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveChart/HypersurfaceFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.HypersurfaceChart

/-!
# A hypersurface of projective space is of finite presentation

Let $R$ be a Noetherian ring and $Z \subseteq \mathbb{P}^n_R$ the closed subscheme cut out by a
homogeneous polynomial $F$.  The standard charts cover $Z$ by affine opens with rings $R[Y_1,
\dots, Y_n]/(F(T_j = 1))$, so that $Z \to \operatorname{Spec} R$ is locally of finite
presentation.

## Main results

* `DCAG.ProjectiveChart.iSup_subschemeChart_eq_top`: the charts cover $Z$.
* `DCAG.ProjectiveChart.locallyOfFinitePresentation_toSpec`: $Z \to \operatorname{Spec} R$ is
  locally of finite presentation.

## References

* [Stacks Project, Tag 01TP](https://stacks.math.columbia.edu/tag/01TP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace DCAG.ProjectiveChart

universe u

variable {R : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {Z : Scheme.{u}}
  (i : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (j : Fin (n + 1))

/-- The standard charts cover a subscheme of projective space. -/
theorem iSup_subschemeChart_eq_top : ⨆ j : Fin (n + 1), subschemeChart i j = ⊤ := by
  have h := TopologicalSpace.Opens.map_iSup i.base
    (fun l : Fin (n + 1) ↦ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X l))
  rw [iSup_basicOpen_X_eq_top R n] at h
  exact h.symm

variable [IsClosedImmersion i] [IsNoetherianRing R] {d : ℕ} (F : MvPolynomial (Fin (n + 1)) R)
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (d • 1))
  (hideal : AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) i = Ideal.span {F})

include hF hideal in
/-- The isomorphism `chartQuotientEquiv` sends the class of a polynomial $y$ to its image in the
functions on the chart. -/
theorem chartQuotientEquiv_mk (y : MvPolynomial (Fin n) R) :
    chartQuotientEquiv i j F hF hideal (Ideal.Quotient.mk _ y) = chartPresentation i j y :=
  rfl

include hF hideal in
/-- Each chart ring of a hypersurface is a finitely presented $R$-algebra. -/
private theorem finitePresentation_chartPresentation_comp_C :
    RingHom.FinitePresentation ((chartPresentation i j).comp MvPolynomial.C) := by
  let : Algebra R Γ(Z, subschemeChart i j) :=
    ((chartPresentation i j).comp MvPolynomial.C).toAlgebra
  let e : (MvPolynomial (Fin n) R ⧸ Ideal.span {dehomCoeff R j F}) ≃ₐ[R]
      Γ(Z, subschemeChart i j) :=
    { chartQuotientEquiv i j F hF hideal with
      commutes' := fun r ↦ chartQuotientEquiv_mk i j F hF hideal (MvPolynomial.C r) }
  exact (Algebra.FinitePresentation.quotient
    (Submodule.fg_span_singleton (dehomCoeff R j F))).equiv e

include hF hideal in
/-- The structure morphism of a hypersurface in projective space over a Noetherian ring is locally
of finite presentation. -/
theorem locallyOfFinitePresentation_toSpec :
    LocallyOfFinitePresentation
      (i ≫ DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n) := by
  refine HasRingHomProperty.of_iSup_eq_top
    (P := @LocallyOfFinitePresentation) (Q := RingHom.FinitePresentation)
    (fun l : Fin (n + 1) ↦ ⟨subschemeChart i l, isAffineOpen_subschemeChart i l⟩)
    (iSup_subschemeChart_eq_top i) fun l ↦ ?_
  set ψ := ((i ≫ DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n).appLE ⊤
    (subschemeChart i l) le_top).hom
  set e : R ≃+* Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have hcomp : ψ.comp e.toRingHom = (chartPresentation i l).comp MvPolynomial.C := by
    ext r
    exact (chartPresentation_C i l r).symm
  have h1 : RingHom.FinitePresentation (ψ.comp e.toRingHom) :=
    hcomp ▸ finitePresentation_chartPresentation_comp_C i l F hF hideal
  have h2 := RingHom.finitePresentation_respectsIso.2 (ψ.comp e.toRingHom) e.symm h1
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply, RingHom.comp_id] at h2

end DCAG.ProjectiveChart

end
