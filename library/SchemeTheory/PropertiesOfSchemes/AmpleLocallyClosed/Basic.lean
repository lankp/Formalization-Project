/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleLocallyClosed/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Pullback of an ample module along a topological embedding

Let `L` be ample on `X` and let `i : X' ⟶ X` be a quasi-compact immersion, an immersion from a
quasi-compact scheme, a quasi-compact topological embedding, or a topological embedding of a
quasi-compact scheme. By [Stacks, Tag 0B3E] the pullback `i^* L` is ample. Here it is
assumed that the nonvanishing loci are compatible with the pullback.

## Main definitions

* `DCAG.AmpleLocallyClosed.pullbackModule`: the pullback `i^* L`.
* `DCAG.AmpleLocallyClosed.SectionPullbackCompatible`: maps on global sections of the powers under
  which nonvanishing loci pull back to nonvanishing loci.

## Main results

* `DCAG.AmpleLocallyClosed.compactSpace_and_isEmbedding_iff`: for quasi-compact `X`, one of the four
  conditions holds if and only if the last does.
* `DCAG.AmpleLocallyClosed.isBasisNonvanishing_pullback`: if the nonvanishing loci of `L` form a
  basis of the topology, so do those of `i^* L`.
* `DCAG.AmpleLocallyClosed.isAmple_modulePullback`: the pullback is ample.

## References

* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.Ample DCAG.AmpleTheory

universe u

namespace DCAG.AmpleLocallyClosed

/-! ### The four conditions -/

/-- Let `X` be quasi-compact. A morphism `i : X' ⟶ X` satisfies one of the four conditions of
[Stacks, Tag 0B3E] if and only if `X'` is quasi-compact and `i` is a homeomorphism onto its image.
-/
theorem compactSpace_and_isEmbedding_iff {X X' : Scheme.{u}} (i : X' ⟶ X)
    (hX : CompactSpace X) :
    ((QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
        (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
        (CompactSpace X' ∧ Topology.IsEmbedding i)) ↔
      (CompactSpace X' ∧ Topology.IsEmbedding i) := by
  refine ⟨?_, fun h ↦ Or.inr (Or.inr (Or.inr h))⟩
  rintro (⟨hq, him⟩ | ⟨hc, him⟩ | ⟨hq, he⟩ | ⟨hc, he⟩)
  · exact ⟨QuasiCompact.compactSpace_of_compactSpace i, let := him; IsPreimmersion.isEmbedding i⟩
  · exact ⟨hc, let := him; IsPreimmersion.isEmbedding i⟩
  · exact ⟨QuasiCompact.compactSpace_of_compactSpace i, he⟩
  · exact ⟨hc, he⟩

/-! ### Compatibility of nonvanishing loci -/

variable {X X' : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- The pullback `i^* L` of `L` along `i`. -/
abbrev pullbackModule : X'.Modules := (modulePullback i.toLRSHom.toShHom).obj L

/-- A family of maps `φ` from the global sections of the powers of `L` to those of `i^* L` is
compatible with pullback if the nonvanishing locus of `φ s` is the preimage of that of `s`. -/
def SectionPullbackCompatible
    (φ : ∀ n : ℕ, Γ(tensorPowModule X L (n : ℤ), ⊤) →
      Γ(tensorPowModule X' (pullbackModule i L) (n : ℤ), ⊤)) : Prop :=
  ∀ (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)),
    (powNonvanishingOpen X' (pullbackModule i L) n (φ n s) : Set X') =
      i.base ⁻¹' (powNonvanishingOpen X L n s : Set X)

/-! ### The basis of nonvanishing loci -/

/-- Let `i` be a topological embedding with compatible maps on sections. If the nonvanishing loci of
the global sections of the positive powers of `L` form a basis of the topology of `X`, then those of
`i^* L` form a basis of the topology of `X'`. -/
theorem isBasisNonvanishing_pullback (hemb : Topology.IsEmbedding i)
    (hbasis : IsBasisNonvanishing X L)
    {φ : ∀ n : ℕ, Γ(tensorPowModule X L (n : ℤ), ⊤) →
      Γ(tensorPowModule X' (pullbackModule i L) (n : ℤ), ⊤)}
    (hφ : SectionPullbackCompatible i L φ) :
    IsBasisNonvanishing X' (pullbackModule i L) := by
  intro x' U' hx'
  obtain ⟨V, hV, hVU⟩ := hemb.isInducing.isOpen_iff.mp U'.isOpen
  have hxV : i.base x' ∈ (⟨V, hV⟩ : X.Opens) := by
    have : x' ∈ (i.base) ⁻¹' V := by rw [hVU]; exact hx'
    exact this
  obtain ⟨n, hn, s, hxs, hsV⟩ := hbasis (i.base x') ⟨V, hV⟩ hxV
  have key : ∀ y, y ∈ powNonvanishingOpen X' (pullbackModule i L) n (φ n s) ↔
      i.base y ∈ powNonvanishingOpen X L n s := fun y ↦ Set.ext_iff.mp (hφ n s) y
  refine ⟨n, hn, φ n s, (key x').2 hxs, fun y hy ↦ ?_⟩
  have : y ∈ (i.base) ⁻¹' V := hsV ((key y).1 hy)
  rw [hVU] at this
  exact this

/-! ### Ampleness -/

/-- Let `L` be ample on `X` and let `i : X' ⟶ X` satisfy one of the four conditions of [Stacks, Tag
0B3E]. Suppose that the nonvanishing loci of `L` form a basis of the topology, that they pull back
to nonvanishing loci of `i^* L`, and that a nonvanishing locus of `i^* L` inside an affine one is
affine. Then `i^* L` is ample. -/
theorem isAmple_modulePullback (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (hbasis : IsBasisNonvanishing X L)
    {φ : ∀ n : ℕ, Γ(tensorPowModule X L (n : ℤ), ⊤) →
      Γ(tensorPowModule X' (pullbackModule i L) (n : ℤ), ⊤)}
    (hφ : SectionPullbackCompatible i L φ)
    (haff : IsAffineOfLeAffine X' (pullbackModule i L)) :
    IsAmple X' (pullbackModule i L) := by
  obtain ⟨hc, hemb⟩ :=
    (compactSpace_and_isEmbedding_iff i hL.compactSpace).mp hi
  exact isAmple_of_isBasisAffineNonvanishing X' _ hc
    (isBasisAffineNonvanishing_of_isBasisNonvanishing X' _
      (isBasisNonvanishing_pullback i L hemb hbasis hφ) haff)

end DCAG.AmpleLocallyClosed
