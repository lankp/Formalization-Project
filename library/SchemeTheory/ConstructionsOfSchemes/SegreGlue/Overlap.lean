/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreGlue/Overlap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY

/-!
# Two graded ring homomorphisms that cross-commute induce the same morphism on the overlap

Let `ψ` and `ψ'` be two homomorphisms of graded rings `𝒜 →+*ᵍ ℬ` that commute across homogeneous
elements of equal degree. The morphisms that they induce agree on the overlap of their standard
opens.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreGlue.CrossComm`: Two graded ring homomorphisms `ψ, ψ' : 𝒜 →+*ᵍ ℬ`
  cross-commute if `ψ a

## Main results

* `DCAG.AlgebraicGeometry.SegreGlue.awayMap_comp_map_comm`: The two maps from `A_{(f)}` to the
  degree-zero localisation at `ψ f · ψ' f` given by `ψ` and by `ψ'` are equal.
* `DCAG.AlgebraicGeometry.SegreGlue.homOfLE_mapAwayHom_comm`: On an open in `D₊(ψ f)`, in `D₊(ψ' f)`
  and in `D₊(ψ f · ψ' f)`, the local morphisms to `Proj 𝒜` given by `f` and by `ψ` and `ψ'` are
  equal.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.SegreGlue

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- Two graded ring homomorphisms `ψ, ψ' : 𝒜 →+*ᵍ ℬ` cross-commute if `ψ a * ψ' b = ψ' a * ψ b` for
all homogeneous elements `a`, `b` of `A` of the same degree. -/
def CrossComm (ψ ψ' : 𝒜 →+*ᵍ ℬ) : Prop :=
  ∀ (e : ℕ) (a b : A), a ∈ 𝒜 e → b ∈ 𝒜 e → ψ a * ψ' b = ψ' a * ψ b

/-- The two maps from `A_{(f)}` to the degree-zero localisation at `ψ f · ψ' f` given by `ψ` and by
`ψ'` are equal. -/
theorem awayMap_comp_map_comm (ψ ψ' : 𝒜 →+*ᵍ ℬ) (H : CrossComm 𝒜 ℬ ψ ψ')
    {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) {x : B} (hx : x = ψ f * ψ' f) :
    (awayMap ℬ (mem_of_mem 𝒜 ℬ ψ' hf) hx).comp (Away.map ψ f) =
      (awayMap ℬ (mem_of_mem 𝒜 ℬ ψ hf) (hx.trans (mul_comm _ _))).comp (Away.map ψ' f) := by
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf y
  have key : ψ a * ψ' f ^ n = ψ' a * ψ f ^ n := by
    rw [← map_pow, ← map_pow]
    exact H (n • d) a (f ^ n) ha (SetLike.pow_mem_graded n hf)
  simp only [RingHom.coe_comp, Function.comp_apply, Away.map_mk, awayMap_mk, Away.val_mk, key]

/-- On an open in `D₊(ψ f)`, in `D₊(ψ' f)` and in `D₊(ψ f · ψ' f)`, the local morphisms to `Proj 𝒜`
given by `f` and by `ψ` and `ψ'` are equal. -/
theorem homOfLE_mapAwayHom_comm (ψ ψ' : 𝒜 →+*ᵍ ℬ) (H : CrossComm 𝒜 ℬ ψ ψ')
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) {x : B} (hx : x = ψ f * ψ' f)
    {W : (AlgebraicGeometry.Proj ℬ).Opens} (hWx : W ≤ Proj.basicOpen ℬ x)
    (hWl : W ≤ Proj.basicOpen ℬ (ψ f)) (hWr : W ≤ Proj.basicOpen ℬ (ψ' f)) :
    (AlgebraicGeometry.Proj ℬ).homOfLE hWl ≫ mapAwayHom 𝒜 ℬ ψ hd hf =
      (AlgebraicGeometry.Proj ℬ).homOfLE hWr ≫ mapAwayHom 𝒜 ℬ ψ' hd hf := by
  have hxl : Proj.basicOpen ℬ x ≤ Proj.basicOpen ℬ (ψ f) :=
    Proj.basicOpen_mono ℬ (ψ f) x ⟨ψ' f, hx⟩
  have hxr : Proj.basicOpen ℬ x ≤ Proj.basicOpen ℬ (ψ' f) :=
    Proj.basicOpen_mono ℬ (ψ' f) x ⟨ψ f, hx.trans (mul_comm _ _)⟩
  have key : (AlgebraicGeometry.Proj ℬ).homOfLE hxl ≫ mapAwayHom 𝒜 ℬ ψ hd hf =
      (AlgebraicGeometry.Proj ℬ).homOfLE hxr ≫ mapAwayHom 𝒜 ℬ ψ' hd hf := by
    rw [mapAwayHom, mapAwayHom,
      ← Proj.basicOpenToSpec_SpecMap_awayMap_assoc ℬ (mem_of_mem 𝒜 ℬ ψ' hf) hx,
      ← Proj.basicOpenToSpec_SpecMap_awayMap_assoc ℬ (mem_of_mem 𝒜 ℬ ψ hf)
        (hx.trans (mul_comm _ _)),
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, awayMap_comp_map_comm 𝒜 ℬ ψ ψ' H hf hx]
  rw [← Scheme.homOfLE_homOfLE _ hWx hxl, ← Scheme.homOfLE_homOfLE _ hWx hxr, Category.assoc,
    Category.assoc, key]

end DCAG.AlgebraicGeometry.SegreGlue
