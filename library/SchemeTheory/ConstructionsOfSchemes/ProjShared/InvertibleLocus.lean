/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjShared/InvertibleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The locus on `Proj 𝒜` cut out by ratios of homogeneous elements of degree difference `d`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and let `d` be a natural number. The ratio locus is the
open subset

`W_d = ⋃ D₊(f g)`,  `f`, `g` homogeneous,  `deg f = deg g + d`,

of `Proj 𝒜` ([Stacks, Tag 01MU]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus`: The union of the standard opens `D₊(f g)` for
  homogeneous `f`, `g` with `deg f = deg g + d` ([Stacks, Tag 01MU (2)]).

## Main results

* `DCAG.AlgebraicGeometry.ProjShared.mem_ratioLocus_iff`: A point lies in the locus if and only if
  some pair of homogeneous elements `f`, `g` with `deg f = deg g + d` both lie outside its
  homogeneous prime.
* `DCAG.AlgebraicGeometry.ProjShared.basicOpen_le_ratioLocus`: The standard open of a homogeneous
  element whose degree divides `d` is contained in the locus: its powers supply the pair `(f, g)`.
* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top`: If the standard
  opens of the homogeneous elements of degree `d` already cover `Proj 𝒜`, the locus for `d` is
  everything.
* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_adjoin_degree_one`: A graded ring
  generated in degree one over its degree-zero part has all of `Proj 𝒜` as its locus, for every `d`.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public section

open AlgebraicGeometry HomogeneousIdeal TopologicalSpace

namespace DCAG.AlgebraicGeometry.ProjShared

universe u w

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The union of the standard opens `D₊(f g)` for homogeneous `f`, `g` with `deg f = deg g + d`
([Stacks, Tag 01MU (2)]). -/
def ratioLocus (d : ℕ) : (Proj 𝒜).Opens :=
  ⨆ (e : ℕ) (f : 𝒜 (e + d)) (g : 𝒜 e), Proj.basicOpen 𝒜 ((f : A) * (g : A))

/-- A point lies in the locus if and only if some pair of homogeneous elements `f`, `g` with `deg f
= deg g + d` both lie outside its homogeneous prime. -/
theorem mem_ratioLocus_iff (d : ℕ) (x : Proj 𝒜) :
    x ∈ ratioLocus 𝒜 d ↔ ∃ (e : ℕ) (f g : A), f ∈ 𝒜 (e + d) ∧ g ∈ 𝒜 e ∧
      f ∉ x.asHomogeneousIdeal ∧ g ∉ x.asHomogeneousIdeal := by
  simp only [ratioLocus, TopologicalSpace.Opens.mem_iSup, Proj.basicOpen_mul,
    TopologicalSpace.Opens.mem_inf, Proj.mem_basicOpen, Subtype.exists]
  exact ⟨fun ⟨e, f, hf, g, hg, hfx, hgx⟩ ↦ ⟨e, f, g, hf, hg, hfx, hgx⟩,
    fun ⟨e, f, g, hf, hg, hfx, hgx⟩ ↦ ⟨e, f, hf, g, hg, hfx, hgx⟩⟩

/-- A `k`-th power of a homogeneous element of degree `n` is homogeneous of any degree `m`
equal to `k * n`. -/
private theorem pow_mem_graded_of_eq {n m : ℕ} {h : A} (hh : h ∈ 𝒜 n) (k : ℕ) (hm : k * n = m) :
    h ^ k ∈ 𝒜 m :=
  hm ▸ SetLike.pow_mem_graded k hh

/-- The standard open of a homogeneous element whose degree divides `d` is contained in
the locus: its powers supply the pair `(f, g)`. -/
theorem basicOpen_le_ratioLocus {n d : ℕ} (hnd : n ∣ d)
    {h : A} (hh : h ∈ 𝒜 n) : Proj.basicOpen 𝒜 h ≤ ratioLocus 𝒜 d := by
  obtain ⟨k, rfl⟩ := hnd
  exact fun x hx ↦ (mem_ratioLocus_iff 𝒜 (n * k) x).mpr
    ⟨n, h ^ (1 + k), h, pow_mem_graded_of_eq 𝒜 hh (1 + k) (by ring), hh,
      fun hmem ↦ hx (x.isPrime.mem_of_pow_mem (1 + k) hmem), hx⟩

/-- If the standard opens of the homogeneous elements of degree `d` already cover `Proj 𝒜`, the
locus for `d` is everything. -/
theorem ratioLocus_eq_top_of_iSup_basicOpen_eq_top {d : ℕ}
    (h : (⨆ f : 𝒜 d, Proj.basicOpen 𝒜 (f : A)) = ⊤) : ratioLocus 𝒜 d = ⊤ :=
  top_le_iff.mp <| h.ge.trans <|
    iSup_le fun f ↦ basicOpen_le_ratioLocus 𝒜 dvd_rfl f.2

/-- A graded ring generated in degree one over its degree-zero part has all of `Proj 𝒜` as its
locus, for every `d`. -/
theorem ratioLocus_eq_top_of_adjoin_degree_one
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun f : 𝒜 1 ↦ (f : A)) = ⊤) (d : ℕ) :
    ratioLocus 𝒜 d = ⊤ :=
  top_le_iff.mp <|
    (Proj.iSup_basicOpen_eq_top' 𝒜 (fun f : 𝒜 1 ↦ (f : A)) (fun f ↦ ⟨1, f.2⟩) hgen).ge.trans <|
      iSup_le fun f ↦ basicOpen_le_ratioLocus 𝒜 (one_dvd d) f.2

end DCAG.AlgebraicGeometry.ProjShared
