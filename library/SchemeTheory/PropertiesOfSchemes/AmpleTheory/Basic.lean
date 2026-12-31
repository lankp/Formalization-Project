/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTheory/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Nonvanishing loci as a basis of the topology

Let `L` be an invertible module on a scheme `X`, and write `X_s` for the nonvanishing locus of a
global section `s` of a positive power of `L`. Conditions (3) and (4) of [Stacks, Tag 01Q3] are that
the opens `X_s`, and the affine ones among them, form a basis of the topology.

## Main definitions

* `DCAG.AmpleTheory.powNonvanishingOpen`: the open `X_s`.
* `DCAG.AmpleTheory.IsBasisNonvanishing`, `DCAG.AmpleTheory.IsBasisAffineNonvanishing`: the two
  conditions.

## Main results

* `DCAG.AmpleTheory.isAmple_iff_forall_affine_nonvanishingOpen`: `L` is ample if and only if `X` is
  quasi-compact and every point lies in an affine `X_s`.
* `DCAG.AmpleTheory.isAmple_of_isBasisAffineNonvanishing`: `L` is ample if `X` is quasi-compact and
  the affine `X_s` form a basis.
* `DCAG.AmpleTheory.isBasis_affineNonvanishingOpens_iff`: condition (4) in terms of
  `TopologicalSpace.Opens.IsBasis`.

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

/-- Every point of an open `U` has an affine open neighbourhood in `U` on which a given invertible
module is trivial. -/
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

/-! ### The two conditions -/

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- The nonvanishing locus of a global section of `L^{⊗ n}`, as an open set. -/
noncomputable def powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) : X.Opens :=
  nonvanishingOpen X (tensorPowModule X L (n : ℤ)) s

/-- The set of `powNonvanishingOpen X L n s` is the nonvanishing locus of `s`. -/
@[simp] theorem coe_powNonvanishingOpen (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    (powNonvanishingOpen X L n s : Set X) = nonvanishingLocus (tensorPowModule X L (n : ℤ)) s :=
  rfl

/-- The opens `X_s`, for global sections `s` of positive powers of `L`, form a basis of the
topology. -/
def IsBasisNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The affine opens `X_s`, for global sections `s` of positive powers of `L`, form a basis of the
topology. -/
def IsBasisAffineNonvanishing : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧
        x ∈ powNonvanishingOpen X L n s ∧ powNonvanishingOpen X L n s ≤ U

/-- The set of the affine opens `X_s`, for global sections `s` of positive powers of `L`. -/
def affineNonvanishingOpens : Set X.Opens :=
  {V | ∃ (n : ℕ) (_ : 1 ≤ n) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)),
    IsAffineOpen (powNonvanishingOpen X L n s) ∧ powNonvanishingOpen X L n s = V}

/-- The set of the affine opens `X_s` is a basis of the topology if and only if
`IsBasisAffineNonvanishing` holds. -/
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

/-- An invertible module on a quasi-compact scheme is ample if the affine `X_s` form a basis of the
topology. -/
theorem isAmple_of_isBasisAffineNonvanishing (hc : CompactSpace X)
    (h : IsBasisAffineNonvanishing X L) : IsAmple X L :=
  (isAmple_iff X L).mpr <| (isAmpleForPowers_iff X _).mpr ⟨hc, fun x ↦ by
    obtain ⟨n, hn, s, haff, hxs, -⟩ := h x ⊤ (Opens.mem_top x)
    exact ⟨n, hn, s, powNonvanishingOpen X L n s, rfl, hxs, haff⟩⟩

/-- An invertible module `L` on `X` is ample if and only if `X` is quasi-compact and every point
lies in an affine `X_s`. -/
theorem isAmple_iff_forall_affine_nonvanishingOpen : IsAmple X L ↔ CompactSpace X ∧
    ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s := by
  rw [isAmple_iff_nonvanishingOpen X L]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ exists_congr fun s ↦ and_comm

/-- If `L` is ample, then every point lies in an affine `X_s`. -/
theorem IsAmple.exists_affine_nonvanishingOpen (h : IsAmple X L) (x : X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen X L n s) ∧ x ∈ powNonvanishingOpen X L n s :=
  ((isAmple_iff_forall_affine_nonvanishingOpen X L).mp h).2 x

/-! ### Affine nonvanishing loci from nonvanishing loci -/

/-- Every open `X_s` that is contained in an affine open is affine. -/
def IsAffineOfLeAffine : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) (U : X.Opens), IsAffineOpen U →
    powNonvanishingOpen X L n s ≤ U → IsAffineOpen (powNonvanishingOpen X L n s)

/-- If the `X_s` form a basis of the topology, and those contained in an affine open are affine,
then the affine `X_s` form a basis. -/
theorem isBasisAffineNonvanishing_of_isBasisNonvanishing (h : IsBasisNonvanishing X L)
    (hPV : IsAffineOfLeAffine X L) : IsBasisAffineNonvanishing X L := fun x U hx ↦ by
  obtain ⟨A, hA, hxA, hAU⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  obtain ⟨n, hn, s, hxs, hsA⟩ := h x A hxA
  exact ⟨n, hn, s, hPV n hn s A hA hsA, hxs, hsA.trans hAU⟩

end DCAG.AmpleTheory
