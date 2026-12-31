/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/GradedFiniteTypeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.AffineGeneration

/-!
# Generation of a graded module by sections over an affine open

Let `𝒜` be a sheaf of `ℤ`-graded algebras on a scheme `Y` and `ℳ` a graded `𝒜`-module.
`SheafOfModules.GradedModule.Generates` says that homogeneous sections `s` over an open `V` generate
`ℳ` locally: every homogeneous section over an open in `V` is locally an `𝒜`-combination of `s`.

## Main results

* `SheafOfModules.GradedModule.generates_of_exists_localComb`: the condition at points
* `SheafOfModules.GradedModule.generates_of_affine_span`: for `V` affine and quasi-coherent pieces,
  it suffices that in every degree finitely many products of the `s i` with sections of `𝒜` over `V`
  span the sections of `ℳ` over `V`.

## Implementation notes

The sections of a piece are a module over `Y.ringCatSheaf.obj.obj (op V)`, not `Γ(Y, V)`, for
instance search; the two rings are equal by definition.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace SheafOfModules.GradedModule

variable {Y : Scheme.{u}} {A : SheafOfModules.GradedAlgebra.{u, u} Y.ringCatSheaf}

/-- A function on `V` as an element of the ring that acts on the sections of a sheaf of modules over
`Y.ringCatSheaf`. It is an abbreviation that only fixes the type. -/
private abbrev scalar {V : Y.Opens} (r : Γ(Y, V)) : ↥(Y.ringCatSheaf.obj.obj (op V)) := r

/-- Homogeneous sections `s` over `V` generate `ℳ` over `V` if every homogeneous section over an
open in `V` is, near each point, an `𝒜`-combination of the restrictions of `s`. -/
theorem generates_of_exists_localComb (M : SheafOfModules.GradedModule.{u, u, u} A)
    {V : Y.Opens} {m : ℕ} (d : Fin m → ℤ) (s : ∀ i, (M.piece (d i)).val.obj (op V))
    (h : ∀ (k : ℤ) (W : Y.Opens) (g : W ⟶ V) (x : (M.piece k).val.obj (op W)) (pt : Y),
      pt ∈ W → ∃ (W' : Y.Opens) (g' : W' ⟶ W), pt ∈ W' ∧
        ∃ c : ∀ i, (A.piece (k - d i)).val.obj (op W'),
          ∑ i, M.smulSection k ((M.piece (d i)).val.restrictₛₗ (g' ≫ g).op (s i)) (c i) =
            (M.piece k).val.restrictₛₗ g'.op x) :
    M.Generates (J := Opens.grothendieckTopology Y) d s := by
  intro k W g x
  rw [Opens.mem_grothendieckTopology]
  intro pt hpt
  obtain ⟨W', g', hptW', c, hc⟩ := h k W g x pt hpt
  exact ⟨W', g', ⟨c, hc⟩, hptW'⟩

/-- The action of a combination of restricted sections of `A` on a restricted section of `M` is the
combination of the restrictions of the products. -/
private theorem smulSection_sum_smul_restrictₛₗ (M : SheafOfModules.GradedModule.{u, u, u} A)
    (k : ℤ) {V W : Y.Opens} (h : W ≤ V) {d : ℤ} (s : (M.piece d).val.obj (op V)) {q : ℕ}
    (b : Fin q → Γ(Y, W)) (c : Fin q → (A.piece (k - d)).val.obj (op V)) :
    M.smulSection k ((M.piece d).val.restrictₛₗ (homOfLE h).op s)
        (∑ j, scalar (b j) • (A.piece (k - d)).val.restrictₛₗ (homOfLE h).op (c j)) =
      ∑ j, scalar (b j) •
        (M.piece k).val.restrictₛₗ (homOfLE h).op (M.smulSection k s (c j)) :=
  (map_sum (M.smulSection k ((M.piece d).val.restrictₛₗ (homOfLE h).op s)) _ Finset.univ).trans
    (Finset.sum_congr rfl fun j _ ↦ (smulSection_smul_right M k _ _ _).trans
      (congrArg (fun z ↦ scalar (b j) • z)
        (smulSection_restrictₛₗ M k (homOfLE h).op s (c j)).symm))

/-- Let `V` be an affine open and `ℳ` a graded module with quasi-coherent pieces. Homogeneous
sections `s` over `V` generate `ℳ` over `V` if in every degree finitely many products of the `s i`
with homogeneous sections of `𝒜` over `V` span the sections of `ℳ` over `V`. -/
theorem generates_of_affine_span (M : SheafOfModules.GradedModule.{u, u, u} A)
    (hqc : ∀ k : ℤ, (M.piece k).IsQuasicoherent)
    {V : Y.Opens} (hV : IsAffineOpen V) {m : ℕ} (d : Fin m → ℤ)
    (s : ∀ i, (M.piece (d i)).val.obj (op V))
    (hspan : ∀ k : ℤ, ∃ (q : ℕ) (c : ∀ i : Fin m, Fin q → (A.piece (k - d i)).val.obj (op V)),
      Submodule.span ↥(Y.ringCatSheaf.obj.obj (op V))
          (Set.range fun ij : Fin m × Fin q ↦ M.smulSection k (s ij.1) (c ij.1 ij.2)) = ⊤) :
    M.Generates (J := Opens.grothendieckTopology Y) d s := by
  classical
  refine generates_of_exists_localComb M d s fun k W g x pt hpt ↦ ?_
  obtain ⟨q, c, hsp⟩ := hspan k
  have := hqc k
  set T : Fin m × Fin q → ↥((M.piece k).val.obj (op V)) :=
    fun ij ↦ M.smulSection k (s ij.1) (c ij.1 ij.2) with hT
  set T' : Fin (m * q) → ↥((M.piece k).val.obj (op V)) :=
    fun t ↦ T (finProdFinEquiv.symm t) with hT'
  have hrange : Set.range T' = Set.range T :=
    finProdFinEquiv.symm.surjective.range_comp T
  have hsp' : Submodule.span ↥(Y.ringCatSheaf.obj.obj (op V)) (Set.range T') = ⊤ := by
    rw [hrange]; exact hsp
  obtain ⟨W', hW'W, hW'V, hptW', a, ha⟩ :=
    AlgebraicGeometry.exists_sum_smul_sections_of_span_eq_top (M.piece k) hV T' hsp'
      (leOfHom g) x pt hpt
  refine ⟨W', homOfLE hW'W, hptW',
    fun i ↦ ∑ j, scalar (a (finProdFinEquiv (i, j))) •
      (A.piece (k - d i)).val.restrictₛₗ (homOfLE hW'V).op (c i j), ?_⟩
  have harrow : (homOfLE hW'W ≫ g) = homOfLE hW'V := Subsingleton.elim _ _
  have hreindex : ∑ t : Fin (m * q), scalar (a t) •
        (M.piece k).val.restrictₛₗ (homOfLE hW'V).op (T' t) =
      ∑ i : Fin m, ∑ j : Fin q, scalar (a (finProdFinEquiv (i, j))) •
        (M.piece k).val.restrictₛₗ (homOfLE hW'V).op (T (i, j)) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [hT', Equiv.symm_apply_apply]
  rw [harrow]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
    smulSection_sum_smul_restrictₛₗ M k hW'V (s i) _ (c i)) (Eq.trans hreindex.symm ?_)
  exact (ha.trans (Finset.sum_congr rfl fun t _ ↦ rfl)).symm

end SheafOfModules.GradedModule
