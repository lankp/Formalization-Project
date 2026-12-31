/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.Subquotient
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-isomorphisms and admissible short exact sequences

An admissible short exact sequence of differential graded modules is a short exact sequence of the
underlying complexes. In a morphism between two such sequences, two quasi-isomorphisms force the
third.

## Main definitions

* `DifferentialGradedModule.admissibleCochainShortComplex`: the short complex of cochain complexes

## Main results

* `DifferentialGradedModule.admissibleCochainShortComplex_shortExact`: it is short exact
* `DifferentialGradedModule.quasiIso_natTrans_app_of_isAdmissibleShortExact`: two out of three for a
  natural transformation of functors to differential graded modules

## References

* [Stacks Project, Tag 09JT](https://stacks.math.columbia.edu/tag/09JT)
* [Stacks Project, Tag 09JK](https://stacks.math.columbia.edu/tag/09JK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, u} R)

/-- The composite of the two maps of an admissible short exact sequence vanishes. -/
theorem comp_eq_zero_of_isAdmissibleShortExact {X Y Z : DifferentialGradedModule.{u, u, u} A}
    (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsAdmissibleShortExact i p) : i ≫ p = 0 := by
  refine Hom.ext (LinearMap.ext fun x ↦ ?_)
  change p.toFun (i.toFun x) = 0
  have hx : i.toFun x ∈ LinearMap.range i.toFun := ⟨x, rfl⟩
  rw [h.exact] at hx
  exact hx

/-- An admissible short exact sequence of right differential graded `A`-modules, read as a short
complex of cochain complexes of modules over the base ring. -/
def admissibleCochainShortComplex {X Y Z : DifferentialGradedModule.{u, u, u} A}
    (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsAdmissibleShortExact i p) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  (ShortComplex.mk i p (comp_eq_zero_of_isAdmissibleShortExact A i p h)).map
    (forgetToCochainComplex A)

private theorem gradedMap_exact_of_isAdmissibleShortExact
    {X Y Z : DifferentialGradedModule.{u, u, u} A} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : IsAdmissibleShortExact i p) (n : ℤ) :
    Function.Exact (i.gradedMap n) (p.gradedMap n) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ : y.1 ∈ LinearMap.range i.toFun := h.exact ▸ congrArg Subtype.val hy
    refine ⟨DirectSum.decompose X.grading x n, Subtype.ext ?_⟩
    change i.toFun ((DirectSum.decompose X.grading x n : X.M)) = (y : Y.M)
    rw [← DirectSum.coe_decompose_apply_map X.grading Y.grading i.toFun
      (fun j z hz ↦ i.map_grading j z hz) x n, hx,
      DirectSum.decompose_of_mem_same Y.grading y.property]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (congrArg (fun f : X ⟶ Z ↦ f.toFun (x : X.M))
      (comp_eq_zero_of_isAdmissibleShortExact A i p h))

/-- The complexes underlying an admissible short exact sequence form a short exact sequence. -/
theorem admissibleCochainShortComplex_shortExact
    {X Y Z : DifferentialGradedModule.{u, u, u} A}
    (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsAdmissibleShortExact i p) :
    (admissibleCochainShortComplex A i p h).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact gradedMap_exact_of_isAdmissibleShortExact A h n
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (i.gradedMap n)
    intro x y hxy
    exact Subtype.ext (h.injective (congrArg Subtype.val hxy))
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (p.gradedMap n)
    intro z
    obtain ⟨y, hy⟩ := h.surjective (z : Z.M)
    have hgraded := DirectSum.coe_decompose_apply_map Y.grading Z.grading p.toFun
      (fun j w hw ↦ p.map_grading j w hw) y n
    rw [hy, DirectSum.decompose_of_mem_same Z.grading z.2] at hgraded
    exact ⟨DirectSum.decompose Y.grading y n, Subtype.ext hgraded.symm⟩

/-- Let two functors send `X → Y → Z` to admissible short exact sequences, and let `τ` be a natural
transformation between them. If `τ` is a quasi-isomorphism at `X` and `Y`, it is one at `Z`; if it
is one at `X` and `Z`, it is one at `Y`. -/
theorem quasiIso_natTrans_app_of_isAdmissibleShortExact {S : Type*} [Category S]
    {F G : S ⥤ DifferentialGradedModule.{u, u, u} A} (t : F ⟶ G) {X Y Z : S}
    (i : X ⟶ Y) (p : Y ⟶ Z)
    (hF : IsAdmissibleShortExact (F.map i) (F.map p))
    (hG : IsAdmissibleShortExact (G.map i) (G.map p)) :
    (QuasiIso ((forgetToCochainComplex A).map (t.app X)) →
        QuasiIso ((forgetToCochainComplex A).map (t.app Y)) →
        QuasiIso ((forgetToCochainComplex A).map (t.app Z))) ∧
      (QuasiIso ((forgetToCochainComplex A).map (t.app X)) →
        QuasiIso ((forgetToCochainComplex A).map (t.app Z)) →
        QuasiIso ((forgetToCochainComplex A).map (t.app Y))) := by
  let U := forgetToCochainComplex.{u, u, u} A
  have comm : ∀ {a b : S} (j : a ⟶ b),
      U.map (t.app a) ≫ U.map (G.map j) = U.map (F.map j) ≫ U.map (t.app b) := fun j ↦ by
    rw [← U.map_comp, ← U.map_comp, t.naturality]
  let φ : admissibleCochainShortComplex A (F.map i) (F.map p) hF ⟶
      admissibleCochainShortComplex A (G.map i) (G.map p) hG :=
    { τ₁ := U.map (t.app X)
      τ₂ := U.map (t.app Y)
      τ₃ := U.map (t.app Z)
      comm₁₂ := comm i
      comm₂₃ := comm p }
  have hF' := admissibleCochainShortComplex_shortExact A _ _ hF
  have hG' := admissibleCochainShortComplex_shortExact A _ _ hG
  exact ⟨HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hF' hG',
    fun h₁ h₃ ↦
      have : QuasiIso φ.τ₁ := h₁
      have : QuasiIso φ.τ₃ := h₃
      DCAG.TotalComplexQuasiIso.quasiIso_τ₂ φ hF' hG'⟩

end DifferentialGradedModule

end
