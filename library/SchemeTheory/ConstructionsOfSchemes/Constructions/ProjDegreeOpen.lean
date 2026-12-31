/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The degree `d` open of the homogeneous spectrum

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and `X = Proj 𝒜`. For an integer `d` let

  `U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆ X`.

If `d ∣ d'` with `d'` positive, then `U_d ⊆ U_{d'}`, and the `U_d` for `d` positive cover `X`.

## Main definitions

* `AlgebraicGeometry.Proj.degreeOpen`: The degree `d` open of `Proj 𝒜`, the union `U_d = ⋃_{f ∈ 𝒜 d}
  D₊(f)` of the projective standard opens of the homogeneous elements of degree exactly `d`.

## Main results

* `AlgebraicGeometry.Proj.degreeOpen_le_of_dvd`: If `d ∣ d'` and `d'` is positive, then `U_d ⊆
  U_{d'}`.
* `AlgebraicGeometry.Proj.basicOpen_le_degreeOpen`: The standard open of a homogeneous element of
  degree `d` is contained in `U_d`.
* `AlgebraicGeometry.Proj.iSup_degreeOpen_eq_top`: The opens `U_d`, for `d` positive, cover `Proj
  𝒜`.

## References

* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public section

namespace AlgebraicGeometry.Proj

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The degree `d` open of `Proj 𝒜`, the union `U_d = ⋃_{f ∈ 𝒜 d} D₊(f)` of the projective standard
opens of the homogeneous elements of degree exactly `d`. -/
@[stacks 01N5]
def degreeOpen (d : ℕ) : (Proj 𝒜).Opens :=
  ⨆ f : 𝒜 d, Proj.basicOpen 𝒜 (f : A)

/-- The standard open of a homogeneous element of degree `d` is contained in `U_d`. -/
theorem basicOpen_le_degreeOpen {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) :
    Proj.basicOpen 𝒜 f ≤ degreeOpen 𝒜 d :=
  le_iSup (fun g : 𝒜 d ↦ Proj.basicOpen 𝒜 (g : A)) ⟨f, hf⟩

/-- If `d ∣ d'` and `d'` is positive, then `U_d ⊆ U_{d'}`. -/
@[stacks 01N5 "divisibility"]
theorem degreeOpen_le_of_dvd {d d' : ℕ} (hdvd : d ∣ d') (hd' : 0 < d') :
    degreeOpen 𝒜 d ≤ degreeOpen 𝒜 d' := by
  obtain ⟨k, rfl⟩ := hdvd
  refine iSup_le fun f ↦ ?_
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd'
  have hpow : (f : A) ^ k ∈ 𝒜 (d * k) := by
    simpa [smul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded k f.2
  exact (Proj.basicOpen_pow 𝒜 (f : A) k hk).symm.trans_le (basicOpen_le_degreeOpen 𝒜 hpow)

/-- The opens `U_d`, for `d` positive, cover `Proj 𝒜`. -/
@[stacks 01N5 "covering"]
theorem iSup_degreeOpen_eq_top :
    (⨆ d : ℕ, ⨆ _ : 0 < d, degreeOpen 𝒜 d) = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  by_contra hx
  refine x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun d hd z hz ↦ ?_)
  by_contra hzx
  exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨d, TopologicalSpace.Opens.mem_iSup.mpr
    ⟨hd, basicOpen_le_degreeOpen 𝒜 hz ((Proj.mem_basicOpen 𝒜 z x).mpr hzx)⟩⟩)

end AlgebraicGeometry.Proj
