/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTheory/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Nonvanishing loci of an invertible module as a basis for the topology

For an invertible module `L` on a scheme `X`, write `X_s` for the nonvanishing locus of a global
section `s` of a positive tensor power of `L`. This file defines the conditions that the opens
`X_s` form a basis for the topology of `X`, and that the affine ones among them do, and compares
them with ampleness of `L`.

## Main definitions

* `DCAG.AmpleTheory.powNonvanishingOpen X L n s`: `X_s` as an open subset, for `s` a global
  section of `L ^⊗ n`.
* `DCAG.AmpleTheory.IsBasisNonvanishing`: the opens `X_s` form a basis for the topology.
* `DCAG.AmpleTheory.IsBasisAffineNonvanishing`: the affine opens `X_s` form a basis for the
  topology.
* `DCAG.AmpleTheory.nonvanishingOpens`, `DCAG.AmpleTheory.affineNonvanishingOpens`: the two
  families of opens, as sets of opens.
* `DCAG.AmpleTheory.IsAffineOfLeAffine`: every `X_s` contained in an affine open is affine.

## Main results

* `DCAG.AmpleTheory.isBasis_nonvanishingOpens_iff`,
  `DCAG.AmpleTheory.isBasis_affineNonvanishingOpens_iff`: the two conditions say exactly that
  the corresponding family is a basis for the topology, as `TopologicalSpace.Opens.IsBasis`.
* `DCAG.AmpleTheory.isAmple_of_isBasisAffineNonvanishing`: on a quasi-compact scheme, if the
  affine `X_s` form a basis, then `L` is ample.
* `DCAG.AmpleTheory.isAmple_iff_forall_affine_nonvanishingOpen`: `L` is ample if and only if `X`
  is quasi-compact and every point of `X` lies in an affine `X_s`.
* `DCAG.AmpleTheory.exists_affineOpen_trivialization`: an invertible module is sectionwise
  trivial on a basis of affine opens.
* `DCAG.AmpleTheory.isBasisAffineNonvanishing_of_isBasisNonvanishing`: under
  `DCAG.AmpleTheory.IsAffineOfLeAffine`, if the `X_s` form a basis, then the affine `X_s` do.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [EGA II, Proposition 4.5.2]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.NonvanishingOpen

universe u

namespace DCAG.AmpleTheory

/-! ### Nonvanishing loci on trivializing affine opens -/

section Local

variable {X : Scheme.{u}}

/-- **An invertible `𝒪_X`-module is sectionwise trivial on a basis of affine opens.** -/
theorem exists_affineOpen_trivialization (M : X.Modules) [IsInvertibleModule X M] {x : X}
    {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U ∧
      Nonempty (DCAG.SheafDescent.Trivialization X.presheaf M.val V) := by
  obtain ⟨W, hxW, ⟨t⟩⟩ := DCAG.SectionProduct.exists_trivialization_at M x
  obtain ⟨V, hV, hxV, hVle⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)
    (show x ∈ U ⊓ W from ⟨hx, hxW⟩)
  exact ⟨V, hV, hxV, hVle.trans inf_le_left,
    ⟨t.comp (homOfLE (hVle.trans inf_le_right))⟩⟩

end Local

/-! ### The two basis clauses -/

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- `X_s` as an open subset of `X`, for `s` a global section of the `n`-th tensor power of an
invertible `𝒪_X`-module. -/
noncomputable def powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) : X.Opens :=
  nonvanishingOpen X (tensorPowModule X L (n : ℤ)) s

/-- The underlying set of `DCAG.AmpleTheory.powNonvanishingOpen X L n s` is the nonvanishing
locus of `s`. -/
@[simp] theorem coe_powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    (powNonvanishingOpen X L n s : Set X) = nonvanishingLocus (tensorPowModule X L (n : ℤ)) s :=
  rfl

/-- The open sets `X_s`, for `s` a global section of a positive tensor power of `L`, form a
basis for the topology of `X`: every open neighbourhood of a point contains an `X_s` containing
the point. -/
def IsBasisNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The open sets `X_s` which are affine, for `s` a global section of a positive tensor power of
`L`, form a basis for the topology of `X`. -/
def IsBasisAffineNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧
        x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The affine open sets `X_s`, for `s` a global section of a positive tensor power of `L`. -/
def affineNonvanishingOpens : Set X.Opens :=
  {V | ∃ (n : ℕ) (_ : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)),
    IsAffineOpen (powNonvanishingOpen X L n s) ∧ powNonvanishingOpen X L n s = V}

/-- **`DCAG.AmpleTheory.IsBasisAffineNonvanishing` says that the affine `X_s` form a basis for
the topology.** -/
theorem isBasis_affineNonvanishingOpens_iff :
    Opens.IsBasis (affineNonvanishingOpens X L) ↔ IsBasisAffineNonvanishing X L := by
  rw [Opens.isBasis_iff_nbhd]
  constructor
  · intro h x U hx
    obtain ⟨V, ⟨n, hn, s, haff, rfl⟩, hxV, hVU⟩ := h hx
    exact ⟨n, hn, s, haff, hxV, hVU⟩
  · intro h U x hx
    obtain ⟨n, hn, s, haff, hxs, hsU⟩ := h x U hx
    exact ⟨_, ⟨n, hn, s, haff, rfl⟩, hxs, hsU⟩

/-! ### Affine nonvanishing loci and ampleness -/

/-- **If the affine `X_s` form a basis for the topology of a quasi-compact scheme `X`, then `L`
is ample.** -/
theorem isAmple_of_isBasisAffineNonvanishing (hc : CompactSpace X)
    (h : IsBasisAffineNonvanishing X L) : IsAmple X L :=
  (isAmple_iff X L).mpr <| (isAmpleForPowers_iff X _).mpr ⟨hc, fun x ↦ by
    obtain ⟨n, hn, s, haff, hxs, -⟩ := h x ⊤ (Opens.mem_top x)
    exact ⟨n, hn, s, powNonvanishingOpen X L n s, rfl, hxs, haff⟩⟩

/-- **`L` is ample if and only if `X` is quasi-compact and every point of `X` lies in an affine
`X_s`.** -/
theorem isAmple_iff_forall_affine_nonvanishingOpen : IsAmple X L ↔ CompactSpace X ∧
    ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s := by
  rw [isAmple_iff_nonvanishingOpen X L]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ exists_congr fun s ↦ and_comm

/-- Every point of a scheme with an ample invertible module lies in an affine `X_s`. -/
theorem IsAmple.exists_affine_nonvanishingOpen (h : IsAmple X L) (x : X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s :=
  ((isAmple_iff_forall_affine_nonvanishingOpen X L).mp h).2 x

/-! ### Affine nonvanishing loci from nonvanishing loci -/

/-- Every nonvanishing locus of a global section of a positive tensor power of `L` that is
contained in an affine open is itself affine. -/
def IsAffineOfLeAffine : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) (U : X.Opens), IsAffineOpen U →
    powNonvanishingOpen X L n s ≤ U → IsAffineOpen (powNonvanishingOpen X L n s)

/-- Under `DCAG.AmpleTheory.IsAffineOfLeAffine`, if the opens `X_s` form a basis for the
topology, then the affine ones among them do. -/
theorem isBasisAffineNonvanishing_of_isBasisNonvanishing (h : IsBasisNonvanishing X L)
    (hPV : IsAffineOfLeAffine X L) : IsBasisAffineNonvanishing X L := fun x U hx ↦ by
  obtain ⟨A, hA, hxA, hAU⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  obtain ⟨n, hn, s, hxs, hsA⟩ := h x A hxA
  exact ⟨n, hn, s, hPV n hn s A hA hsA, hxs, hsA.trans hAU⟩

end DCAG.AmpleTheory

end
