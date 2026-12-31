/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Basic

/-!
# Pullback of an ample module along an affine morphism or an embedding

Let `i : X' ⟶ X` be a morphism of schemes and `L` an invertible module on `X`.

## Main definitions

* `DCAG.AmplePullback.BasicOpenIsPowNonvanishing`: every basic open of an affine `X_s` is some
  `X_t`, for sections `s` and `t` of positive powers of `L`.

## Main results

* `DCAG.AmplePullback.powNonvanishingOpen_pullbackPowSection`: `X'_{i^* s} = i⁻¹(X_s)`.
* `DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom`: `i^* L` is ample for `L` ample and `i`
  affine.
* `DCAG.AmplePullback.isBasisNonvanishing_of_isAmple`: if `L` is ample with the property above, then
  the opens `X_s` are a basis of the topology.
* `DCAG.AmplePullback.isAmple_modulePullback`: if `L` is ample with the property above, then `i^* L`
  is ample for `i` an immersion or a homeomorphism onto its image, where `i` or `X'` is
  quasi-compact.

## References

* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory

universe u

namespace DCAG.AmplePullback

section Pullback

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- The nonvanishing open of the pullback of a section is the inverse image of its nonvanishing
open. -/
theorem powNonvanishingOpen_pullbackPowSection (n : ℕ)
    (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    powNonvanishingOpen X' (DCAG.AmpleLocallyClosed.pullbackModule i L) n
        (DCAG.NonvanishingPullback.pullbackPowSection i L n s) =
      i ⁻¹ᵁ powNonvanishingOpen X L n s :=
  Opens.ext (DCAG.NonvanishingPullback.sectionPullbackCompatible i L n s)

/-- If `L` is ample, then every point of `X'` lies in `X'_{i^* s}` for a section `s` of a positive
power of `L` with `X_s` affine. -/
theorem exists_mem_powNonvanishingOpen_pullbackPowSection (hL : IsAmple X L) (x' : X') :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧
        x' ∈ powNonvanishingOpen X' (DCAG.AmpleLocallyClosed.pullbackModule i L) n
          (DCAG.NonvanishingPullback.pullbackPowSection i L n s) := by
  obtain ⟨n, hn, s, haff, hxs⟩ :=
    IsAmple.exists_affine_nonvanishingOpen X L hL (i.base x')
  refine ⟨n, hn, s, haff, ?_⟩
  rw [powNonvanishingOpen_pullbackPowSection i L n s]
  exact hxs

/-- If `L` is ample, `X'` is quasi-compact and `X'_{i^* s}` is affine whenever `X_s` is, then
`i^* L` is ample. -/
private theorem isAmple_modulePullback_of_forall_isAffineOpen (hc : CompactSpace X')
    (hL : IsAmple X L)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) →
        IsAffineOpen (powNonvanishingOpen X' (DCAG.AmpleLocallyClosed.pullbackModule i L) n
          (DCAG.NonvanishingPullback.pullbackPowSection i L n s))) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) := by
  refine (isAmple_iff_forall_affine_nonvanishingOpen X' _).mpr ⟨hc, fun x' ↦ ?_⟩
  obtain ⟨n, hn, s, haff, hx'⟩ := exists_mem_powNonvanishingOpen_pullbackPowSection i L hL x'
  exact ⟨n, hn, _, h n hn s haff, hx'⟩

/-- The pullback of an ample module along an affine morphism is ample. -/
theorem isAmple_modulePullback_of_isAffineHom [IsAffineHom i] (hL : IsAmple X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) := by
  refine isAmple_modulePullback_of_forall_isAffineOpen i L
    (have := hL.compactSpace; QuasiCompact.compactSpace_of_compactSpace i) hL
    fun n hn s haff ↦ ?_
  rw [powNonvanishingOpen_pullbackPowSection i L n s]
  exact haff.preimage i

end Pullback

section Basis

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- Every basic open of an affine nonvanishing open of a section of a positive power of `L` is the
nonvanishing open of a section of a positive power of `L`. -/
def BasicOpenIsPowNonvanishing : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
    IsAffineOpen (powNonvanishingOpen X L n s) →
      ∀ g : Γ(X, powNonvanishingOpen X L n s), ∃ m : ℕ, 1 ≤ m ∧
        ∃ t : Γ(tensorPowModule X L (m : ℤ), ⊤),
          powNonvanishingOpen X L m t = X.basicOpen g

/-- If `L` is ample and every basic open of an affine `X_s` is some `X_t`, then the opens `X_s` are
a basis of the topology. -/
theorem isBasisNonvanishing_of_isAmple (h : BasicOpenIsPowNonvanishing X L) (hL : IsAmple X L) :
    IsBasisNonvanishing X L := by
  intro x U hx
  obtain ⟨n, hn, s, haff, hxs⟩ := IsAmple.exists_affine_nonvanishingOpen X L hL x
  obtain ⟨g, hgU, hxg⟩ := haff.exists_basicOpen_le (V := U) ⟨x, hx⟩ hxs
  obtain ⟨m, hm, t, ht⟩ := h n hn s haff g
  exact ⟨m, hm, t, ht ▸ hxg, ht ▸ hgU⟩

end Basis

section Main

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- Let `L` be ample, and let every basic open of an affine `X_s` be some `X_t`. Then `i^* L` is
ample for `i` an immersion or a homeomorphism onto its image, where `i` or `X'` is quasi-compact. -/
theorem isAmple_modulePullback (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (h : BasicOpenIsPowNonvanishing X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  DCAG.NonvanishingPullback.isAmple_modulePullback' i L hL hi
    (isBasisNonvanishing_of_isAmple X L h hL)

end Main



end DCAG.AmplePullback
