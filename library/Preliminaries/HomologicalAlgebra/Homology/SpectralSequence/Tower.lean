/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/SpectralSequence/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity
import Preliminaries.Tags.StacksAttribute

/-! # The towers `B_r ⊆ Z_r ⊆ E_{r₀}` of a spectral sequence: Stacks 011N and 011O

Stacks 011N: a spectral sequence `(E_r, d_r)` in an abelian category has towers of subobjects
`0 = B_1 ⊆ B_2 ⊆ ⋯ ⊆ B_r ⊆ ⋯ ⊆ Z_r ⊆ ⋯ ⊆ Z_2 ⊆ Z_1 = E_1` of `E_1` with `E_r = Z_r/B_r`:
`B_2 = Im d_1`, `Z_2 = Ker d_1`, `B_3` is the unique subobject of `E_1` containing `B_2` with
`B_3/B_2 = Im(d_2)`, `Z_3` the one with `Z_3/B_2 = Ker(d_2)`, and so on. Stacks 011O: (1) if
`Z_∞ = ⋂ Z_r` and `B_∞ = ⋃ B_r` exist, the limit is `E_∞ = Z_∞/B_∞`; (2) the spectral sequence
degenerates at `E_r` if `d_r, d_{r+1}, …` all vanish, and then `E_r = E_{r+1} = ⋯ = E_∞`.

The spectral sequence is Mathlib's `SpectralSequence C c r₀` (any shape family `c`, any
starting page `r₀`, so also the graded and bigraded variants of 0AMI), and the towers are built
at every position `pq : κ` inside `E_{r₀}^{pq} = (E.page r₀).X pq`; the only hypothesis is
`[Abelian C]`.

* `SpectralSequence.TowerData E pq k` bundles the level `k` (`r = r₀ + k`) of the towers:
  subobjects `B ≤ Z` of `E_{r₀}^{pq}` and an identification `iso : E_{r₀+k}^{pq} ≅ Z/B`.
  `TowerData.q : Z_r ↠ E_r` is the quotient map (`q_iso_hom`, `isColimitCokernelCoforkQ`,
  `map_kernelSubobject_q : Ker q = B_r`). `TowerData.step` is Stacks' recursion:
  `Z_{r+1} = q⁻¹(Ker d_r)` and `B_{r+1} = q⁻¹(Im d_r)` inside `Z_r` (`Z'`, `B'`), pushed into
  `E_{r₀}` along `Z_r ⊆ E_{r₀}` (`step_Z`, `step_B`), and
  `E_{r+1} ≅ H(E_r) ≅ Ker d_r/Im d_r ≅ Z_{r+1}/B_{r+1}` (`step_iso`) by transport of
  subquotients along the epimorphism `q` and the monomorphism `Z_r ⊆ E_{r₀}`
  (`Abelian.Subobject.cokernelOfLEPullbackIso`, `cokernelOfLEMapIso` in
  `Preliminaries.HomologicalAlgebra.Abelian.Subobject`, `HomologicalComplex.homologyIsoCokernelOfLE`
  in
  `StacksCore.Algebra.Homology.ShortComplex.HomologicalComplex`). Stacks' "unique subobject
  containing `B_r` with given quotient" is `step_Z_unique`, `step_B_unique` (at the level of
  `E_{r₀}`; these carry the tag) and `Z'_unique`, `B'_unique` (inside `Z_r`); `step_q` computes
  `Z_{r+1} ↠ E_{r+1}` as the restriction of `q` followed by `Ker d_r ⟶ H(E_r) ≅ E_{r+1}`.
* `SpectralSequence.towerData E pq k` is the recursion (`towerDataZero`: `Z_{r₀} = ⊤`,
  `B_{r₀} = ⊥`), and `E.Z pq r`, `E.B pq r : Subobject E_{r₀}^{pq}` are the `ℤ`-indexed towers
  (`⊤`, `⊥` for `r ≤ r₀`), with `B_le_Z`, `Z_antitone`, `B_monotone`, `Z_self`, `B_self`,
  `Z_add_natCast`, `B_add_natCast`, the tag `pageIsoSubquotient : E_r ≅ Z_r/B_r` (011N), the
  quotient map `E.q pq r : Z_r ↠ E_r` (`q_pageIsoSubquotient_hom`) and the `r`-indexed
  recursion `Z_add_one`, `B_add_one`, with the base step `Z_add_one_self : Z_{r₀+1} = Ker d_{r₀}`,
  `B_add_one_self : B_{r₀+1} = Im d_{r₀}`. `pageOfNat`, `TowerData.Z'`, `TowerData.B'`, `Z` and
  `B` are `abbrev`s on purpose: the `r`-indexed statements are proved by instantiating
  `k`-indexed ones at `(r - r₀).toNat`, which needs the definitions to unfold at reducible
  transparency. `TowerData.step` is an `abbrev` for a different reason: `T.step.Z` must be
  reducibly `(Subobject.map T.Z.arrow).obj T.Z'` for `step_q` and the edge-map compatibilities to
  typecheck (with a `def`, their statements are "not type-correct under the implicit
  transparency level"); the price is that `simp` may expand `T.step.iso` into its four-fold
  composite (`step_iso`), and `step_Z`, `step_B` are `dsimp`-redundant.
* `q_add_one : Z_{r+1} ↠ E_{r+1}` is the class of `Z_{r+1} ⊆ Z_r ↠ E_r` (in `liftCycles` form,
  `r`-indexed; `TowerData.step_q_eq_liftCycles`, `TowerData.step_q_ι` are the `k`-indexed
  versions), with `kernelSubobject_q : Ker(Z_r ↠ E_r) = B_r` inside `Z_r`. The `Ungraded.*`
  restatements `Ungraded.Z_add_one_self`, `B_add_one_self`, `Z_add_one`, `B_add_one` spell the
  same facts with `Ungraded.d`: `rw [hd]` with `hd : E.d r = …` never fires on
  `(E.page r).d () ((ComplexShape.refl Unit).next ())`.
* Relation to the edge maps of mathlib#25848
  (`Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.EdgeStep`):
  `Z_add_one_of_hasEdgeEpiAt` (`d_r` out of `pq` vanishes, so `Z_{r+1} = Z_r`),
  `B_add_one_of_hasEdgeMonoAt` (`d_r` into `pq` vanishes, so `B_{r+1} = B_r`), and through
  `E_r ≅ Z_r/B_r` the edge maps are the maps induced on subquotients by `Z_{r+1} ⊆ Z_r`, resp.
  `B_r ⊆ B_{r+1}`: `TowerData.step_q_edgeMonoStep`, `q_edgeEpiStep`, `edgeMonoStep_iso_hom`,
  `edgeEpiStep_iso_hom` (`k`-indexed) and `edgeMonoStep_pageIsoSubquotient_hom`,
  `edgeEpiStep_pageIsoSubquotient_hom` (`r`-indexed).
* Stacks 011O (1). `E_∞` is Riou's `pageInfinity` (mathlib#25848, ported in
  `Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity`): the stable page
  `E_{rMin pq}` when
  `E.HasPageInfinityAt pq` (all differentials into and out of `pq` vanish from some page on),
  and `0` otherwise. In the stabilising case the towers are eventually constant
  (`Z_eq_of_rMin_le`, `B_eq_of_rMin_le`), so `Z_∞ = ⋂ Z_r` and `B_∞ = ⋃ B_r` exist, as
  `Z (rMin pq)` and `B (rMin pq)` (the tags `isGLB_range_Z`, `isLUB_range_B`, phrased as
  0121 (8) phrases `⋂ F^iA`), and the tag is `pageInfinityIsoSubquotient : E_∞ ≅ Z_∞/B_∞`.
  When `Subobject E_{r₀}` is a complete lattice, `⨅ r, Z r` and `⨆ r, B r` are these bounds by
  `IsGLB.sInf_eq` and `IsLUB.sSup_eq`; no such statement is made here, because the `InfSet`
  instance on `Subobject` is found only when the universe of `WellPowered` is spelled out.
  In general, `limitObj hZ hB` is Stacks' limit `Z_∞/B_∞`, for any `Z_∞`, `B_∞` with
  `hZ : IsGLB (Set.range (E.Z pq)) Z_∞` and `hB : IsLUB (Set.range (E.B pq)) B_∞`
  (`le_of_isGLB_of_isLUB` gives `B_∞ ≤ Z_∞`); where the pages stabilise it is `pageInfinity`
  (`limitObjIsoPageInfinity`).
* Stacks 011O (2). `DegeneratesAt E r` is the tagged predicate; `DegeneratesAt.hasEdgeEpiAt`,
  `hasEdgeMonoAt`, `hasPageInfinityAt`, `hasEdgeMonoAtFrom`, `hasEdgeEpiAtFrom` are theorems
  (not instances), `Z_eq`, `B_eq` say the towers are constant from `r` on, and the remark
  `E_r = E_{r+1} = ⋯ = E_∞` is `DegeneratesAt.pageIso` (`E_r ≅ E_{r'}`) and
  `DegeneratesAt.pageInfinityIso` (`E_∞ ≅ E_{r'}`), for every `r' ≥ r`.

Not done: functoriality of the towers in `E` (a morphism of spectral sequences maps `Z_r`, `B_r`
into `Z'_r`, `B'_r`), and Riou's one-sided `edgeMono`/`edgeEpi` (`E_∞ ↪ E_r`, `E_r ↠ E_∞`) in
tower terms.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

variable (E : SpectralSequence C c r₀) (pq : κ)

/-! ### Stacks 011O (2): degeneration -/

/-- Stacks 011O (2): the spectral sequence degenerates at `E_r` if `d_r, d_{r+1}, …` all
vanish. -/
@[stacks 011O "(2) degeneration at `E_r`: all differentials `d_{r'}`, `r' ≥ r`, vanish"]
def DegeneratesAt (r : ℤ) (hr : r₀ ≤ r := by lia) : Prop :=
  ∀ (r' : ℤ) (_ : r ≤ r') (pq pq' : κ), (E.page r').d pq pq' = 0

namespace DegeneratesAt

variable {E} {r : ℤ} {hr : r₀ ≤ r} (h : E.DegeneratesAt r hr)
include h

/-- Degeneration at `E_r` gives `HasEdgeEpiAt` at every position on every page `E_{r'}`,
`r' ≥ r`. -/
theorem hasEdgeEpiAt (r' : ℤ) (hr' : r ≤ r') (pq : κ) : E.HasEdgeEpiAt pq r' :=
  ⟨by lia, fun pq' => h r' hr' pq pq'⟩

/-- Degeneration at `E_r` gives `HasEdgeMonoAt` at every position on every page `E_{r'}`,
`r' ≥ r`. -/
theorem hasEdgeMonoAt (r' : ℤ) (hr' : r ≤ r') (pq : κ) : E.HasEdgeMonoAt pq r' :=
  ⟨by lia, fun pq' => h r' hr' pq' pq⟩

/-- Stacks 011O, remark: if the spectral sequence degenerates at `E_r`, the pages stabilise at
every position, so that Riou's `pageInfinity` is Stacks' limit `E_∞`. -/
theorem hasPageInfinityAt (pq : κ) : E.HasPageInfinityAt pq :=
  ⟨⟨r, hr, fun r' hr' => h.hasEdgeMonoAt r' hr' pq⟩,
    ⟨r, hr, fun r' hr' => h.hasEdgeEpiAt r' hr' pq⟩⟩

/-- Under degeneration at `E_r`, `rToMin pq ≤ r`. -/
theorem rToMin_le (pq : κ) [E.HasPageInfinityAt pq] : E.rToMin pq ≤ r :=
  E.rToMin_LE pq r ⟨hr, fun r' hr' => h.hasEdgeMonoAt r' hr' pq⟩

/-- Under degeneration at `E_r`, `rFromMin pq ≤ r`. -/
theorem rFromMin_le (pq : κ) [E.HasPageInfinityAt pq] : E.rFromMin pq ≤ r :=
  E.rFromMin_LE pq r ⟨hr, fun r' hr' => h.hasEdgeEpiAt r' hr' pq⟩

/-- Under degeneration at `E_r`, all differentials into `pq` vanish from `E_r` on. -/
theorem hasEdgeMonoAtFrom (pq : κ) [E.HasPageInfinityAt pq] : E.HasEdgeMonoAtFrom pq r :=
  ⟨h.rToMin_le pq⟩

/-- Under degeneration at `E_r`, all differentials out of `pq` vanish from `E_r` on. -/
theorem hasEdgeEpiAtFrom (pq : κ) [E.HasPageInfinityAt pq] : E.HasEdgeEpiAtFrom pq r :=
  ⟨h.rFromMin_le pq⟩

/-- Stacks 011O, remark: if the spectral sequence degenerates at `E_r`, then
`E_r = E_{r+1} = ⋯ = E_∞`: at every position `pq`, the infinity page is `E_{r'}^{pq}` for every
`r' ≥ r`. -/
@[stacks 011O "remark: degeneration at `E_r` gives `E_r = E_{r+1} = ⋯ = E_∞`"]
noncomputable def pageInfinityIso (pq : κ) (r' : ℤ) (hr' : r ≤ r' := by lia) :
    E.pageInfinity pq ≅ (E.page r' (hr.trans hr')).X pq :=
  haveI := h.hasPageInfinityAt pq
  haveI := h.hasEdgeMonoAtFrom pq
  haveI := h.hasEdgeEpiAtFrom pq
  haveI := E.hasEdgeMonoAtFrom_of_GE pq r r' hr'
  haveI := E.hasEdgeEpiAtFrom_of_GE pq r r' hr'
  E.pageInfinityIso pq r'

end DegeneratesAt

end SpectralSequence

end CategoryTheory
