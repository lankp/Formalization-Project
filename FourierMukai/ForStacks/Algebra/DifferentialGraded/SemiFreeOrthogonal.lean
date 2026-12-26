/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFreeLift
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomComplexExtGeneral

/-!
# Homomorphisms out of a semi-free module and quasi-isomorphisms

Let `B` be a differential graded algebra vanishing in positive (cohomological) degrees, and `F` a
semi-free right differential graded `B`-module [Avr98, §1.3].  This file proves the statement on
`Hom` of [Avr98, Proposition 1.3.2]: a quasi-isomorphism `β : U ⟶ V` induces bijections
`Hom_K(F, U⟦n⟧) → Hom_K(F, V⟦n⟧)` on homotopy classes of morphisms.

A homomorphism from `F` to an acyclic module `C`, such as the mapping cone of `β`, is homotopic to
zero: it is a lifting of `F ⟶ 0` through the surjective quasi-isomorphism `C ⟶ 0`, as the zero
homomorphism is, and two liftings are homotopic by [Avr98, Proposition 1.3.1].  Hence
`Hom(F, β)`, whose mapping cone is `Hom(F, C(β))`, is a quasi-isomorphism.

## Main results

* `DifferentialGradedModule.IsSemiFree.homotopic_zero_of_acyclic`: homomorphisms from a semi-free
  module to an acyclic one are homotopic to zero.
* `DifferentialGradedModule.IsSemiFree.bijective_comp_of_quasiIso`: [Avr98, Proposition 1.3.2],
  the statement on `Hom`.

## Implementation notes

The mapping cone enters through the homotopy category: `β` is a quasi-isomorphism exactly when its
cone is acyclic (`DifferentialGradedModule.acyclic_trW_eq_quasiIsomorphisms` of AxiomMath), and
the long exact sequence of `Hom(F, -)` for the triangle of the cone gives the bijections
(Mathlib's `CategoryTheory.ObjectProperty.isColocal_trW`).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3.

## Tags

differential graded module, semi-free, homotopy category, quasi-isomorphism, mapping cone
-/

public section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}
  {F U V : DifferentialGradedModule.{u, v, w} B}

/-- Every homomorphism from a semi-free module to an acyclic module `C` is homotopic to zero: it
and the zero homomorphism are liftings of `F ⟶ 0` through the surjective quasi-isomorphism
`C ⟶ 0`. -/
theorem IsSemiFree.homotopic_zero_of_acyclic [F.IsSemiFree]
    {C : DifferentialGradedModule.{u, v, w} B} (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥)
    (hC : C.toCochainComplex.Acyclic) (φ : F ⟶ C) : Homotopic φ 0 := by
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := DifferentialGradedModule.{u, v, w} B)
  have hZM (z : Z.M) : z = 0 := congrArg (fun f : Z ⟶ Z ↦ f.toFun z) (hZ.eq_of_src (𝟙 Z) 0)
  have hZa (i : ℤ) : ((forgetToCochainComplex B).obj Z).ExactAt i :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((HomologicalComplex.homologyFunctor _ _ i).map_isZero
        ((forgetToCochainComplex B).map_isZero hZ))
  have hq : QuasiIso ((forgetToCochainComplex B).map (0 : C ⟶ Z)) :=
    ⟨fun i ↦ (quasiIsoAt_iff_exactAt _ i (hC i)).2 (hZa i)⟩
  exact IsSemiFree.homotopic_of_comp_eq hB (0 : C ⟶ Z)
    (fun z ↦ ⟨0, (map_zero _).trans (hZM z).symm⟩) hq
    (hZ.eq_of_tgt _ _)

/-- **Proposition 1.3.2** [Avr98], the statement on `Hom`. A quasi-isomorphism `β : U ⟶ V` induces
bijections on the homotopy classes of morphisms of every degree from a semi-free module.

Source statement: "If $F$ is a semi-free DG module, then each quasi-isomorphism $\beta\colon U\to V$
of DG modules over $A$ induces quasi-isomorphisms $\operatorname{Hom}_A(F,\beta)\colon
\operatorname{Hom}_A(F,U)\to\operatorname{Hom}_A(F,V)$; $F\otimes_A\beta\colon F\otimes_AU\to
F\otimes_AV$."

This is the first assertion, read on cohomology: by
`DifferentialGradedModule.General.homComplexHomologyEquiv` of AxiomMath (Stacks Tag 09LC) the `n`-th
cohomology of $\operatorname{Hom}_A(F,U)$ is the group of morphisms `F ⟶ U⟦n⟧` in the homotopy
category, on which $\operatorname{Hom}_A(F,\beta)$ acts by composition with `β⟦n⟧`. The hypothesis
`hB` is the source's standing convention that $A_i = 0$ for $i < 0$, in the cohomological
grading. -/
@[paper Avr98 "1.3.2" "(the statement on Hom)"]
theorem IsSemiFree.bijective_comp_of_quasiIso [F.IsSemiFree]
    (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) (β : U ⟶ V)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) (n : ℤ) :
    Function.Bijective fun f : (toHomotopyCategory B).obj F ⟶ ((toHomotopyCategory B).obj U)⟦n⟧ ↦
      f ≫ ((toHomotopyCategory B).map β)⟦n⟧' := by
  have hF' := fun C hC φ ↦ IsSemiFree.homotopic_zero_of_acyclic (F := F) (C := C) hB hC φ
  rw [← General.leftOrthogonal_acyclic_iff, ← ObjectProperty.isColocal_trW] at hF'
  have h : (acyclic B).trW ((toHomotopyCategory B).map β) := by
    rw [acyclic_trW_eq_quasiIsomorphisms]
    exact (quasiIsomorphisms_map_iff B β).2 hβq
  exact hF' _ ((MorphismProperty.IsCompatibleWithShift.iff (acyclic B).trW _ n).2 h)

end DifferentialGradedModule
