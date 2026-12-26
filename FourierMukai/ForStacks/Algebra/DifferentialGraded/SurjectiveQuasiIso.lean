/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.ModuleCatSurjectiveQuasiIso
public import FourierMukai.ForMathlib.Algebra.Homology.ShortComplex.ModuleCatQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPGeneral

/-!
# Surjective quasi-isomorphisms of differential graded modules

Let `β : U ⟶ V` be a homomorphism of right differential graded modules over a differential
graded algebra `B` (AxiomMath's `DifferentialGradedModule`, Stacks 09JI).  If `β` is a
quasi-isomorphism it satisfies the cycle-and-boundary criterion
`DifferentialGradedModule.General.IsQuasiIsomorphism` of AxiomMath, and if moreover `β` is
surjective then its kernel is acyclic: every cycle of `U` killed by `β` is the boundary of an
element killed by `β`.  This is the homology exact sequence of `0 → Ker β → U → V → 0`, Mathlib's
`CategoryTheory.ShortComplex.ShortExact.acyclic_X₁`, as it enters the lifting arguments of
[Avr98, Proposition 1.3.1].

## Main results

* `DifferentialGradedModule.General.isQuasiIsomorphism_of_quasiIso`: a homomorphism whose
  underlying cochain map is a quasi-isomorphism satisfies the cycle-and-boundary criterion.
* `DifferentialGradedModule.Hom.exists_d_eq_of_surjective_of_quasiIso`: the kernel of a surjective
  quasi-isomorphism is acyclic.

## Implementation notes

`DifferentialGradedModule.General.isQuasiIsomorphism_of_quasiIso` is the converse of AxiomMath's
`DifferentialGradedModule.General.quasiIso_of_isQuasiIsomorphism`, at independent universes for
the base ring, the algebra and the modules; AxiomMath has it for a single universe
(`DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso`).  The homology of the cochain complex
is read on elements by `CategoryTheory.ShortComplex.exists_f_eq_of_quasiIso` and
`CategoryTheory.ShortComplex.exists_f_eq_sub_of_quasiIso`, and the acyclicity of the kernel by
`HomologicalComplex.exists_d_eq_of_epi_of_quasiIso`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3.
* [Stacks Project, Tag 09JK](https://stacks.math.columbia.edu/tag/09JK)

## Tags

differential graded module, quasi-isomorphism, acyclic kernel
-/

public section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

/-- The differential of the cochain complex underlying a differential graded module `M`, from
degree `n` to a degree `m` with `n + 1 = m`, is the differential of `M` on elements. -/
theorem coe_toCochainComplex_d_apply (M : DifferentialGradedModule.{u, v, w} B) {n m : ℤ}
    (h : n + 1 = m) (x : M.grading n) :
    (M.toCochainComplex.d n m x : M.grading m).val = M.d x := by
  subst h
  rw [toCochainComplex_d]
  rfl

variable {U V : DifferentialGradedModule.{u, v, w} B}

/-- A homomorphism of differential graded modules whose underlying cochain map is a
quasi-isomorphism satisfies the cycle-and-boundary criterion: in every degree, every cocycle of
the target is the image of a cocycle of the source up to a boundary, and a cocycle of the source
whose image is a boundary is a boundary. -/
theorem General.isQuasiIsomorphism_of_quasiIso (β : U ⟶ V)
    (hβ : QuasiIso ((forgetToCochainComplex B).map β)) : General.IsQuasiIsomorphism β := by
  intro n
  have hq : QuasiIsoAt β.toCochainMap n := (quasiIso_iff _).mp hβ n
  have : ShortComplex.QuasiIso ((HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map
      β.toCochainMap) :=
    (quasiIsoAt_iff' β.toCochainMap (n - 1) n (n + 1) (by simp) (by simp)).mp hq
  have hd {P : DifferentialGradedModule.{u, v, w} B} {k m : ℤ} (hm : k + 1 = m)
      (x : P.grading k) (y : P.grading m) :
      P.toCochainComplex.d k m x = y ↔ P.d x.val = y.val := by
    refine Subtype.ext_iff.trans ?_
    rw [coe_toCochainComplex_d_apply P hm]
  refine ⟨fun y hy hdy ↦ ?_, fun x hx hdx ⟨z, hz, hdz⟩ ↦ ?_⟩
  · obtain ⟨x, hx, z, hz⟩ := ShortComplex.exists_f_eq_sub_of_quasiIso
      ((HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map β.toCochainMap)
      (y := (⟨y, hy⟩ : V.grading n)) ((hd rfl _ 0).2 hdy)
    exact ⟨x.val, x.property, (hd rfl _ 0).1 hx, z.val, z.property, (hd (by lia) _ _).1 hz⟩
  · obtain ⟨y, hy⟩ := ShortComplex.exists_f_eq_of_quasiIso
      ((HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map β.toCochainMap)
      (x := (⟨x, hx⟩ : U.grading n)) ((hd rfl _ 0).2 hdx)
      (y := (⟨z, hz⟩ : V.grading (n - 1))) ((hd (by lia) _ _).2 hdz)
    exact ⟨y.val, y.property, (hd (by lia) _ _).1 hy⟩

/-- **The kernel of a surjective quasi-isomorphism is acyclic.**  If `β : U ⟶ V` is a surjective
quasi-isomorphism of differential graded modules, then every cocycle `z` of `U` of degree `n + 1`
with `β z = 0` is the differential of an element `y` of degree `n` with `β y = 0`.
This is Mathlib's `CategoryTheory.ShortComplex.ShortExact.acyclic_X₁` for
`0 → Ker β → U → V → 0`. -/
theorem Hom.exists_d_eq_of_surjective_of_quasiIso (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun) (hβq : QuasiIso ((forgetToCochainComplex B).map β))
    {n : ℤ} {z : U.M} (hz : z ∈ U.grading (n + 1)) (hdz : U.d z = 0) (hβz : β.toFun z = 0) :
    ∃ y ∈ U.grading n, β.toFun y = 0 ∧ U.d y = z := by
  have hepi : Epi ((forgetToCochainComplex B).map β) :=
    HomologicalComplex.epi_of_epi_f _ fun i ↦ (ModuleCat.epi_iff_surjective _).2 fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := Hom.exists_mem_grading_of_surjective hβ y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨y, hβy, hdy⟩ := HomologicalComplex.exists_d_eq_of_epi_of_quasiIso
    ((forgetToCochainComplex B).map β) (i := n) (j := n + 1) (k := n + 1 + 1) (by simp) (by simp)
    (⟨z, hz⟩ : U.grading (n + 1))
    (Subtype.ext ((coe_toCochainComplex_d_apply U rfl _).trans hdz)) (Subtype.ext hβz)
  exact ⟨(y : U.grading n).1, (y : U.grading n).2, congrArg Subtype.val hβy,
    (coe_toCochainComplex_d_apply U rfl y).symm.trans (congrArg Subtype.val hdy)⟩

end DifferentialGradedModule
