/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/LeftOrthogonalAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; general universes; the proof uses
the triangulated structure and the telescope; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSumHomotopy
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPFiltrationInduction
public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism

/-!
# Differential graded modules without maps to acyclic modules

The differential graded modules `P` for which `Hom_{K(A)}(P, N) = 0` for all acyclic `N` form a
triangulated subcategory of `K(A)` with direct sums. It contains the shifts of `A`, hence all
modules with property (P).

## Main results

* `DifferentialGradedModule.leftOrthogonal_acyclic_iff`: the condition in terms of homotopies.
* `DifferentialGradedModule.leftOrthogonal_acyclic_directSumObj`: direct sums.
* `DifferentialGradedModule.leftOrthogonal_acyclic_of_admissibleFiltration`: filtrations.
* `DifferentialGradedModule.leftOrthogonal_acyclic_of_propertyP`: modules with property (P).

## References

* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM)
-/

@[expose] public section

open CategoryTheory

universe t u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- In an acyclic differential graded module every homogeneous cocycle is a coboundary. -/
theorem exists_d_eq_of_acyclic {N : DifferentialGradedModule.{u, v, w} A}
    (hN : N.toCochainComplex.Acyclic) (m : ℤ)
    (x : N.M) (hx : x ∈ N.grading (m + 1)) (hdx : N.d x = 0) : ∃ y ∈ N.grading m, N.d y = x := by
  have h := hN (m + 1)
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨y, hy⟩ := h (⟨x, hx⟩ : N.grading (m + 1))
    (Subtype.ext ((toCochainComplex_d_apply N rfl ⟨x, hx⟩).trans hdx))
  exact ⟨(y : N.grading m).val, (y : N.grading m).property,
    (toCochainComplex_d_apply N rfl y).symm.trans (congrArg Subtype.val hy)⟩

/-- A differential graded module `M` satisfies `Hom_{K(A)}(M, N) = 0` for all acyclic `N` if and
only if all homomorphisms from `M` to acyclic differential graded modules are null-homotopic. -/
theorem leftOrthogonal_acyclic_iff (M : DifferentialGradedModule.{u, v, w} A) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M) ↔
      ∀ N : DifferentialGradedModule.{u, v, w} A, N.toCochainComplex.Acyclic → ∀ g : M ⟶ N,
        Homotopic g 0 := by
  refine ⟨fun hM N hN g ↦ (toHomotopyCategory_map_eq_zero_iff g).mp (hM _ hN), fun hM Y f hY ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (toHomotopyCategory A).map_surjective (X := M) (Y := Y.as) f
  exact (toHomotopyCategory_map_eq_zero_iff g).mpr (hM _ hY g)

variable (A) in
/-- `Hom_{K(A)}(⨁ᵢ A[kᵢ], N) = 0` for acyclic `N`. -/
theorem leftOrthogonal_acyclic_directSumShifts {ι : Type t} (k : ι → ℤ) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (directSumShifts A k)) := by
  classical
  refine (leftOrthogonal_acyclic_iff _).mpr fun N hN g ↦ homotopic_zero_of_directSumShifts g fun i ↦
    ?_
  refine exists_d_eq_of_acyclic hN (-k i - 1) _ ?_ ?_
  · rw [sub_add_cancel]
    exact g.map_grading _ _ (of_one_mem_directSumShifts_grading i)
  · refine (LinearMap.congr_fun g.map_d _).symm.trans
      ((congrArg g.toFun (directSumShifts_d_of_one i)).trans (map_zero _))

variable (A) in
/-- `Hom_{K(A)}(A[k], N) = 0` for acyclic `N`. -/
@[stacks 09K1 "acyclic modules"]
theorem leftOrthogonal_acyclic_shift_regularModule (k : ℤ) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (shift (regularModule A) k)) := by
  refine (leftOrthogonal_acyclic_iff _).mpr fun N hN g ↦ ?_
  obtain ⟨H⟩ := (leftOrthogonal_acyclic_iff _).mp (leftOrthogonal_acyclic_directSumShifts A
    fun _ : PUnit.{v + 1} ↦ k) N hN
    (directSumDesc fun _ ↦ g)
  let i := directSumInj (fun _ : PUnit.{v + 1} ↦ shift (regularModule A) k) PUnit.unit
  refine (toHomotopyCategory_map_eq_iff g 0).mp ?_
  have h : g = i ≫ directSumDesc fun _ ↦ g :=
    (directSumInj_comp_directSumDesc (fun _ ↦ g) PUnit.unit).symm
  rw [h, Functor.map_comp, toHomotopyCategory_map_eq H, ← Functor.map_comp, Limits.comp_zero]

/-- The condition `Hom_{K(A)}(-, N) = 0` for all acyclic `N` is stable under direct sums. -/
theorem leftOrthogonal_acyclic_directSumObj {ι : Type t}
    (N : ι → DifferentialGradedModule.{u, v, max t w} A)
    (hN : ∀ i, (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (N i))) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (directSumObj N)) := by
  classical
  intro Y f hY
  exact directSum_homotopyCategory_hom_ext f 0 fun i ↦
    (hN i _ hY).trans Limits.comp_zero.symm

section Admissible

variable {K L M : DifferentialGradedModule.{u, v, w} A} {i : K ⟶ L} {p : L ⟶ M}
  (h : IsAdmissibleShortExact i p)
include h

/-- In an admissible short exact sequence `0 → K → L → M → 0`, if `K` and `M` have no maps to
acyclic modules in `K(A)`, then neither has `L`. -/
theorem IsAdmissibleShortExact.leftOrthogonal_acyclic₂
    (hK : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj K))
    (hM : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M)) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj L) :=
  (acyclic A).leftOrthogonal.ext_of_isTriangulatedClosed₂
    _ (isDistinguishedTriangle_associatedTriangle i p h) hK hM

/-- In an admissible short exact sequence `0 → K → L → M → 0`, if `K` and `L` have no maps to
acyclic modules in `K(A)`, then neither has `M`. -/
theorem IsAdmissibleShortExact.leftOrthogonal_acyclic₃
    (hK : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj K))
    (hL : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj L)) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M) :=
  (acyclic A).leftOrthogonal.ext_of_isTriangulatedClosed₃
    _ (isDistinguishedTriangle_associatedTriangle i p h) hK hL

end Admissible

/-- Let `F₀ ⊆ F₁ ⊆ ⋯` be an exhaustive filtration of `P` whose inclusions are admissible
monomorphisms. If `F₀` and the quotients `Qᵢ = Fᵢ₊₁ / Fᵢ` have no maps to acyclic modules in `K(A)`,
then neither has `P`. -/
theorem leftOrthogonal_acyclic_of_admissibleFiltration {P : DifferentialGradedModule.{u, v, w} A}
    {F Q : ℕ → DifferentialGradedModule.{u, v, w} A} {ι : ∀ i, F i ⟶ P}
    {incl : ∀ i, F i ⟶ F (i + 1)}
    {quot : ∀ i, F (i + 1) ⟶ Q i} (hι : ∀ i, Function.Injective (ι i).toFun)
    (hincl : ∀ i x, (ι (i + 1)).toFun ((incl i).toFun x) = (ι i).toFun x)
    (h : ∀ i, IsAdmissibleShortExact (incl i) (quot i)) (hexh : ∀ x : P.M, ∃ i y, (ι i).toFun y = x)
    (h₀ : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (F 0)))
    (hQ : ∀ i, (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (Q i))) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P) := by
  have hF (i : ℕ) : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (F i)) := by
    induction i with
    | zero => exact h₀
    | succ i ih => exact (h i).leftOrthogonal_acyclic₂ ih (hQ i)
  have hS := leftOrthogonal_acyclic_directSumObj F hF
  exact (isAdmissibleShortExact_telescopeMap hι hincl (fun i ↦ (h i).admissibleMono)
    hexh).leftOrthogonal_acyclic₃ hS hS

/-- If `P` has property (P), then `Hom_{K(A)}(P, N) = 0` for all acyclic differential graded modules
`N`. -/
@[stacks 09KM]
theorem leftOrthogonal_acyclic_of_propertyP {P : DifferentialGradedModule.{u, v, max v w} A}
    (F : PropertyPFiltration P) :
    (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P) :=
  PropertyPFiltration.induction (fun P ↦ (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (fun e ↦ (acyclic A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e))
    (fun _ ↦ leftOrthogonal_acyclic_directSumShifts A)
    (fun _ _ ↦ leftOrthogonal_acyclic_directSumObj)
    (fun _ _ h ↦ h.leftOrthogonal_acyclic₂) (fun _ _ h ↦ h.leftOrthogonal_acyclic₃) F

end DifferentialGradedModule
