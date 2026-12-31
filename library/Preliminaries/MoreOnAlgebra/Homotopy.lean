/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Homotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.MoreOnAlgebra.Functoriality

/-!
# Null-homotopy of multiplication on the Koszul complex

Let `f` be a finite sequence in a commutative ring `R`.  Multiplication by each `f i` is
null-homotopic on the Koszul complex of `f`, so the ideal of the sequence annihilates its homology.

## Main results

* `Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator`: multiplication by `f i` is
  null-homotopic on `Koszul.seqComplex f` for every `i`, and `Ideal.span (Set.range f)` is
  contained in the annihilator of `(Koszul.seqComplex f).homology n` for every `n`.

## References

* [Stacks Project, Tag 0663](https://stacks.math.columbia.edu/tag/0663)
* [Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626)
-/

@[expose] public section

open CategoryTheory
open scoped ExteriorAlgebra

namespace Koszul

/-- Left multiplication by the `i`-th standard basis vector of `Fin r → R`, restricted to a
map of exterior powers `⋀ⁿ → ⋀ⁿ⁺¹`. This is the degreewise component of the null-homotopy
of multiplication by `f i` on the Koszul complex. See also [EGA, III 1.1.7]. -/
noncomputable def wedgeLeft {R : Type*} [CommRing R] {r : ℕ}
    (i : Fin r) (n : ℕ) :
    (⋀[R]^n (Fin r → R)) →ₗ[R] (⋀[R]^(n + 1) (Fin r → R)) :=
  LinearMap.codRestrict _
    ((LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single i 1))).comp
      (⋀[R]^n (Fin r → R)).subtype)
    (fun x ↦ by simpa [add_comm] using
      SetLike.mul_mem_graded (Koszul.ι_mem_one (Pi.single i 1)) x.2)

/-- The homotopy identity for `wedgeLeft`: contracting after wedging, plus wedging after
contracting, is multiplication by `f i`. This is `Koszul.smul_eq_contraction_add_contraction`
(Stacks Tag 0626) for the dual vector `Koszul.seqDual f` and the basis vector `Pi.single i 1`. -/
lemma contraction_wedgeLeft_add_wedgeLeft_contraction
    {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R) (i : Fin r) (n : ℕ)
    (x : ⋀[R]^n (Fin r → R)) :
    Koszul.contraction (Koszul.seqDual f) (wedgeLeft i n x : ExteriorAlgebra R (Fin r → R)) +
        ExteriorAlgebra.ι R (Pi.single i 1) *
          Koszul.contraction (Koszul.seqDual f) (x : ExteriorAlgebra R (Fin r → R)) =
      f i • (x : ExteriorAlgebra R (Fin r → R)) := by
  simpa [wedgeLeft, add_comm] using
    (Koszul.smul_eq_contraction_add_contraction (Koszul.seqDual f) (Pi.single i 1)
      (x : ExteriorAlgebra R (Fin r → R))).symm

/-- The Koszul differential vanishes on the exterior power `⋀⁰`, which consists of scalars. -/
lemma contraction_zero_degree {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R)
    (x : ⋀[R]^0 (Fin r → R)) :
    Koszul.contraction (Koszul.seqDual f) (x : ExteriorAlgebra R (Fin r → R)) = 0 := by
  have hx : (x : ExteriorAlgebra R (Fin r → R)) ∈
      Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R 0)) := by
    rw [exteriorPower.ιMulti_span_fixedDegree]
    exact x.2
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ _ hx ↦ by simp [hx]) hx
  obtain ⟨v, rfl⟩ := hy
  simp [ExteriorAlgebra.ιMulti, Koszul.contraction]

/-- Multiplication by `f i` on the Koszul complex of `f` is null-homotopic, the homotopy
being left multiplication by the `i`-th standard basis vector. -/
theorem nullHomotopic {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R)
    (i : Fin r) : Nonempty (Homotopy (f i • 𝟙 (Koszul.seqComplex f)) 0) := by
  let h (n m : ℕ) (e : (ComplexShape.down ℕ).Rel m n) :
      (Koszul.seqComplex f).X n ⟶ (Koszul.seqComplex f).X m :=
    ModuleCat.ofHom (wedgeLeft i n) ≫ eqToHom (by rw [← show n + 1 = m from e]; rfl)
  refine ⟨(Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)).trans
    (Homotopy.nullHomotopy' h)⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (k₀ := 0) rfl (by simp),
      Koszul.seqComplex_d]
    have hx := contraction_wedgeLeft_add_wedgeLeft_contraction f i 0 x
    rw [contraction_zero_degree f x, mul_zero, add_zero] at hx
    exact hx.symm
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n + 2) (k₁ := n + 1) (k₀ := n) rfl rfl,
      Koszul.seqComplex_d, Koszul.seqComplex_d]
    exact ((add_comm _ _).trans
      (contraction_wedgeLeft_add_wedgeLeft_contraction f i (n + 1) x)).symm

/-- The map induced on homology by the scalar multiple `a • 𝟙 C` of the identity chain map
is multiplication by `a`. -/
theorem homologyMap_smul_id {R : Type*} [CommRing R] (a : R)
    (C : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    HomologicalComplex.homologyMap (a • 𝟙 C) n = a • 𝟙 _ := by
  have hcyc : HomologicalComplex.cyclesMap (a • 𝟙 C) n = a • 𝟙 _ := by
    rw [← cancel_mono (C.iCycles n), HomologicalComplex.cyclesMap_i]
    simp [Linear.smul_comp, Linear.comp_smul]
  rw [← cancel_epi (C.homologyπ n), HomologicalComplex.homologyπ_naturality, hcyc]
  simp [Linear.smul_comp, Linear.comp_smul]

/-- Multiplication by each member of a finite sequence is null-homotopic on its Koszul complex,
and the ideal generated by the sequence annihilates every Koszul homology module. -/
@[stacks 0663]
theorem koszulSeq_smul_nullHomotopic_and_span_le_annihilator
    {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R) :
    (∀ i, Nonempty (Homotopy (f i • 𝟙 (Koszul.seqComplex f)) 0)) ∧
      ∀ n, Ideal.span (Set.range f) ≤
        Module.annihilator R ((Koszul.seqComplex f).homology n) := by
  refine ⟨nullHomotopic f, fun n ↦ Ideal.span_le.2 ?_⟩
  rintro a ⟨i, rfl⟩
  apply Module.mem_annihilator.mpr
  intro x
  have H := Classical.choice (nullHomotopic f i)
  have hm := H.homologyMap_eq n
  rw [homologyMap_smul_id, HomologicalComplex.homologyMap_zero] at hm
  simpa using congrArg (fun q ↦ q.hom x) hm

end Koszul
