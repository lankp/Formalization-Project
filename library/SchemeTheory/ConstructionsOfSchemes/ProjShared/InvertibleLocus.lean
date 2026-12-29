/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjShared/InvertibleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover

/-!
# The locus on `Proj 𝒜` cut out by ratios of homogeneous elements of degree difference `d`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and let `d` be a natural number. Tag 01MU identifies
the largest open of `Proj 𝒜` on which every twist `𝒪(dn)` is invertible and every
multiplication map `𝒪(dn) ⊗ 𝒪(dm) → 𝒪(dn + dm)` is an isomorphism with the open subset

`W_d = ⋃ D₊(f g)`,  `f`, `g` homogeneous,  `deg f = deg g + d`,

the point being that on `D₊(fg)` the ratio `f/g = f²/(fg)` is a degree-`d` unit of the
localization and its powers generate every `𝒪(dn)`. This file is about the right-hand side only:
it defines `W_d` and proves the lattice facts about it that do not mention the twisting sheaves,
so that a proof of the Tag 01MU identity only has to supply the sheaf-theoretic half.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus`: the open `W_d`.

## Main results

* `DCAG.AlgebraicGeometry.ProjShared.mem_ratioLocus_iff`: the pointwise description.
* `DCAG.AlgebraicGeometry.ProjShared.basicOpen_le_ratioLocus`: `D₊(h) ⊆ W_d` for `h`
  homogeneous of a degree dividing `d`.
* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top`: if the
  standard opens of the elements of `𝒜 d` already cover, then `W_d = Proj 𝒜`.
* `DCAG.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_adjoin_degree_one`: if `A` is
  generated over `𝒜 0` by `𝒜 1`, then `W_d = Proj 𝒜` for every `d`.

## Implementation notes

The witnesses for `basicOpen_le_ratioLocus` are powers of a single element. For `h ∈ 𝒜 n` and
`d = n k`, taking
`g = h` of degree `e = n` and `f = h^{1+k}` of degree `n(1+k) = e + d` gives
`f g = h^{2+k}`, whose standard open is `D₊(h)` because the exponent is positive; no case
distinction on `k` is needed, so the lemma also covers `d = 0`. Monotonicity in `d` along
divisibility replaces a pair `(f, g)` by `(f^k, g^k)`, which multiplies both the common degree
and the difference by `k`; the degenerate factor `k = 0` is handled by `ratioLocus_zero`, which
is witnessed by `f = g = 1`.

The last result is the form in which the identity is used downstream: a graded ring generated in
degree one has all of `Proj 𝒜` as its invertible locus, for every `d`, which is why `𝒪(n)` is
invertible on such a `Proj`. It is deduced from Mathlib's
`AlgebraicGeometry.Proj.iSup_basicOpen_eq_top'`, so the hypothesis is the algebra-generation one
and not a spanning condition on an ideal.

The grading lives in a `SetLike` type `σ : Type w` independent of `A : Type u`, as in Mathlib's
`Proj` and in the Stacks source; nothing here assumes `𝒜` is a family of submodules or that `A`
is an algebra over a field.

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

/-- The union of the standard opens `D₊(f g)` for homogeneous `f`, `g` with
`deg f = deg g + d`. This is the open subset appearing as part (2) of Tag 01MU. -/
public def ratioLocus (d : ℕ) : (Proj 𝒜).Opens :=
  ⨆ (e : ℕ) (f : 𝒜 (e + d)) (g : 𝒜 e), Proj.basicOpen 𝒜 ((f : A) * (g : A))

/-- A point lies in the locus exactly when some pair of homogeneous elements `f`, `g` with
`deg f = deg g + d` both lie outside its homogeneous prime. -/
public theorem mem_ratioLocus_iff (d : ℕ) (x : Proj 𝒜) :
    x ∈ ratioLocus 𝒜 d ↔ ∃ (e : ℕ) (f g : A), f ∈ 𝒜 (e + d) ∧ g ∈ 𝒜 e ∧
      f ∉ x.asHomogeneousIdeal ∧ g ∉ x.asHomogeneousIdeal := by
  simp only [ratioLocus, TopologicalSpace.Opens.mem_iSup, Proj.basicOpen_mul,
    TopologicalSpace.Opens.mem_inf, Proj.mem_basicOpen, Subtype.exists]
  exact ⟨fun ⟨e, f, hf, g, hg, hfx, hgx⟩ => ⟨e, f, g, hf, hg, hfx, hgx⟩,
    fun ⟨e, f, g, hf, hg, hfx, hgx⟩ => ⟨e, f, hf, g, hg, hfx, hgx⟩⟩

/-- A `k`-th power of a homogeneous element of degree `n` is homogeneous of any degree `m`
equal to `k * n`. -/
private theorem pow_mem_graded_of_eq {n m : ℕ} {h : A} (hh : h ∈ 𝒜 n) (k : ℕ) (hm : k * n = m) :
    h ^ k ∈ 𝒜 m :=
  hm ▸ SetLike.pow_mem_graded k hh

/-- The standard open of a homogeneous element whose degree divides `d` is contained in
the locus: its powers supply the pair `(f, g)`. -/
public theorem basicOpen_le_ratioLocus {n d : ℕ} (hnd : n ∣ d)
    {h : A} (hh : h ∈ 𝒜 n) : Proj.basicOpen 𝒜 h ≤ ratioLocus 𝒜 d := by
  obtain ⟨k, rfl⟩ := hnd
  exact fun x hx => (mem_ratioLocus_iff 𝒜 (n * k) x).mpr
    ⟨n, h ^ (1 + k), h, pow_mem_graded_of_eq 𝒜 hh (1 + k) (by ring), hh,
      fun hmem => hx (x.isPrime.mem_of_pow_mem (1 + k) hmem), hx⟩

/-- If the standard opens of the homogeneous elements of degree `d` already cover `Proj 𝒜`, the
locus for `d` is everything. -/
public theorem ratioLocus_eq_top_of_iSup_basicOpen_eq_top {d : ℕ}
    (h : (⨆ f : 𝒜 d, Proj.basicOpen 𝒜 (f : A)) = ⊤) : ratioLocus 𝒜 d = ⊤ :=
  top_le_iff.mp <| h.ge.trans <|
    iSup_le fun f => basicOpen_le_ratioLocus 𝒜 dvd_rfl f.2

/-- A graded ring generated in degree one over its degree-zero part has all of `Proj 𝒜` as its
locus, for every `d`. -/
public theorem ratioLocus_eq_top_of_adjoin_degree_one
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun f : 𝒜 1 => (f : A)) = ⊤) (d : ℕ) :
    ratioLocus 𝒜 d = ⊤ :=
  top_le_iff.mp <|
    (Proj.iSup_basicOpen_eq_top' 𝒜 (fun f : 𝒜 1 => (f : A)) (fun f => ⟨1, f.2⟩) hgen).ge.trans <|
      iSup_le fun f => basicOpen_le_ratioLocus 𝒜 (one_dvd d) f.2

end DCAG.AlgebraicGeometry.ProjShared

end
