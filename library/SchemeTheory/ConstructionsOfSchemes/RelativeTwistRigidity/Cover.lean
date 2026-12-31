/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Cover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Basic

/-!
# Restriction of homogeneous sections between affine opens

Let `A` be a quasi-coherent graded `𝒪_S`-algebra and `U ⊆ V` affine opens of `S`. Every homogeneous
section over `U` becomes the restriction of a section over `V` after multiplication by a power of
any `f ∈ Γ(S, V)` with `D(f) ⊆ U`, and these `f` generate the unit ideal of `Γ(S, U)`.

## Main definitions

* `innerBasicSections`: the restrictions to `U` of the functions `f` on `V` with `D(f) ⊆ U`.

## Main results

* `span_innerBasicSections`: the functions `f` on `V` with `D(f) ⊆ U` generate the unit ideal of
  `Γ(S, U)`.
* `exists_basicOpen_strHom_notMem`: for every point of `Proj Γ(U, A)` there is a function `f` on `V`
  with `D(f) ⊆ U` whose image does not vanish at the point.
* `exists_pow_smul_eq_resPiece`: if `D(f) ⊆ U`, every homogeneous section over `U`, times a power of
  `f`, is the restriction of a section over `V` of the same degree.
* `exists_pow_mul_eq_res`: if `D(f) ⊆ U`, every homogeneous element of the ring of sections over
  `U`, times the image of a power of `f`, is the restriction of an element over `V` of the same
  degree.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DirectSum
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeTwistRigidity

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) {U V : S.Opens}

/-- The restrictions to `U` of the functions `f` on `V` with `D(f) ⊆ U`. -/
def innerBasicSections (h : U ≤ V) : Set Γ(S, U) :=
  S.presheaf.map (homOfLE h).op '' {f : Γ(S, V) | S.basicOpen f ≤ U}

/-- The functions `f` on `V` with `D(f) ⊆ U` generate the unit ideal of `Γ(S, U)`. -/
theorem span_innerBasicSections (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) : Ideal.span (innerBasicSections (S := S) h) = ⊤ := by
  refine hU.self_le_iSup_basicOpen_iff.mp fun ξ hξ ↦ ?_
  obtain ⟨f, hfU, hξf⟩ := hV.exists_basicOpen_le (V := U) ⟨ξ, hξ⟩ (h hξ)
  have hmem : S.presheaf.map (homOfLE h).op f ∈ innerBasicSections (S := S) h := ⟨f, hfU, rfl⟩
  refine le_iSup (fun t : (innerBasicSections (S := S) h) ↦ S.basicOpen (t : Γ(S, U)))
    ⟨_, hmem⟩ ?_
  rw [Scheme.basicOpen_res]
  exact ⟨hξ, hξf⟩

/-- For every point of `Proj Γ(U, A)` there is a function `f` on `V` with `D(f) ⊆ U` whose image
does not vanish at the point. -/
theorem exists_basicOpen_strHom_notMem (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (x : ProjectiveSpectrum (A.grading U)) :
    ∃ f : Γ(S, V), S.basicOpen f ≤ U ∧
      A.strHom U (S.presheaf.map (homOfLE h).op f) ∉ x.asHomogeneousIdeal := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hle : Ideal.span (innerBasicSections (S := S) h) ≤
      Ideal.comap (A.strHom U) x.asHomogeneousIdeal.toIdeal := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨f, hf, rfl⟩
    exact hcon f hf
  rw [span_innerBasicSections (S := S) h hU hV] at hle
  have h1 : (1 : A.sectionRing U) ∈ x.asHomogeneousIdeal.toIdeal := by
    have h2 := hle (Submodule.mem_top (x := (1 : Γ(S, U))))
    rw [Ideal.mem_comap, map_one] at h2
    exact h2
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The restriction from `W` to `V` followed by the restriction from `V` to `U` is the restriction
from `W` to `U`. -/
theorem presheaf_map_map {U V W : S.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (r : Γ(S, W)) :
    S.presheaf.map (homOfLE hUV).op (S.presheaf.map (homOfLE hVW).op r) =
      S.presheaf.map (homOfLE (hUV.trans hVW)).op r :=
  (Functor.map_comp_apply S.presheaf (homOfLE hVW).op (homOfLE hUV).op r).symm

/-- The homomorphism `res` is `resRingHom` on elements. -/
theorem res_apply {U V : S.Opens} (h : U ≤ V) (x : A.sectionRing V) :
    A.res h x = A.resRingHom h x := rfl

/-! ### Extension of homogeneous sections -/

/-- If `D(f) ⊆ U`, every homogeneous section over `U`, times a power of `f`, is the restriction of a
section over `V` of the same degree. -/
theorem exists_pow_smul_eq_resPiece (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (f : Γ(S, V)) (hf : S.basicOpen f ≤ U) (k : ℕ)
    (y : A.sectionPieces U k) :
    ∃ (N : ℕ) (b : A.sectionPieces V k),
      S.presheaf.map (homOfLE h).op f ^ N • y = A.resPiece h k b := by
  have hD : S.basicOpen f = S.basicOpen (S.presheaf.map (homOfLE h).op f) := by
    rw [Scheme.basicOpen_res]
    exact (inf_eq_right.mpr hf).symm
  obtain ⟨a, m, hm⟩ := A.exists_resPiece_eq (U := V) (V := S.basicOpen f) hV f rfl
    (hf.trans h) k (A.resPiece hf k y)
  have hd : A.resPiece hf k
      (S.presheaf.map (homOfLE h).op f ^ m • y - A.resPiece h k a) = 0 := by
    rw [map_sub, A.resPiece_smul, A.resPiece_comp, map_pow, presheaf_map_map, ← map_pow, hm,
      sub_self]
  obtain ⟨l, hl⟩ := A.exists_pow_smul_eq_zero (U := U) (V := S.basicOpen f) hU
    (S.presheaf.map (homOfLE h).op f) hD hf k _ hd
  have h1 : S.presheaf.map (homOfLE h).op f ^ l •
      (S.presheaf.map (homOfLE h).op f ^ m • y) =
      S.presheaf.map (homOfLE h).op f ^ l • A.resPiece h k a := by
    rw [← sub_eq_zero, ← smul_sub]
    exact hl
  refine ⟨l + m, f ^ l • a, ?_⟩
  rw [A.resPiece_smul, map_pow, ← h1, smul_smul, ← pow_add]

/-- If `D(f) ⊆ U`, every homogeneous element of the ring of sections over `U`, times the image of a
power of `f`, is the restriction of an element over `V` of the same degree. -/
theorem exists_pow_mul_eq_res (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (f : Γ(S, V)) (hf : S.basicOpen f ≤ U) (k : ℕ) (a : A.grading U k) :
    ∃ (N : ℕ) (c : A.grading V k),
      (a : A.sectionRing U) * A.strHom U (S.presheaf.map (homOfLE h).op f ^ N) =
        A.res h (c : A.sectionRing V) := by
  obtain ⟨y, hy⟩ := a.2
  obtain ⟨N, b, hb⟩ := exists_pow_smul_eq_resPiece A h hU hV f hf k y
  refine ⟨N, ⟨DirectSum.of (A.sectionPieces V) k b, A.of_mem_grading V b⟩, ?_⟩
  rw [← hy, mul_comm, A.strHom_mul_of, hb, res_apply A, A.resRingHom_of]

end DCAG.AlgebraicGeometry.RelativeTwistRigidity

end
