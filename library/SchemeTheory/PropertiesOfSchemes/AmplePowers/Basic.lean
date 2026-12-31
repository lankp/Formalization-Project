/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePowers/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk

/-!
# The nonvanishing locus of a section, and ampleness for a family of powers

An invertible module `L` on a scheme `X` is ample ([Stacks, Tag 01PS]) if `X` is quasi-compact and
every point lies in an affine open `X_s = {x ∈ X ∣ s ∉ 𝔪_x L_x}`, for a global section `s` of a
power `L^{⊗ n}` with `n ≥ 1`. Here `X_s` is defined for every module, and ampleness for every family
of modules indexed by the integers.

## Main definitions

* `DCAG.Ample.nonvanishingLocus M s`: the set `X_s`.
* `DCAG.Ample.IsAmpleForPowers X pow`: ampleness, for the family `pow : ℤ → X.Modules`.

## Main results

* `DCAG.Ample.nonvanishingLocus_smul`: `X_{r · s} = X.basicOpen r ∩ X_s` for `r ∈ Γ(X, 𝒪_X)`.
* `DCAG.Ample.nonvanishingLocus_congr`: `X_s` is invariant under isomorphisms of modules.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [EGA II, Definition 4.5.3]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DCAG.ModuleStalk

universe u

namespace DCAG.Ample

variable {X : Scheme.{u}} {M N : X.Modules}

/-! ### The nonvanishing locus of a global section -/

/-- The nonvanishing locus `X_s` of a global section `s` of a module `M`: the points at which the
germ of `s` is not in `𝔪_x M_x`. -/
noncomputable def nonvanishingLocus (M : X.Modules) (s : Γ(M, ⊤)) : Set X :=
  {x | (M.presheaf.Γgerm x).hom s ∉ maximalSmul M x}

/-- A point `x` lies in `X_s` exactly when the germ of `s` at `x` is not in `𝔪_x M_x`. -/
theorem mem_nonvanishingLocus_iff (M : X.Modules) (s : Γ(M, ⊤)) (x : X) :
    x ∈ nonvanishingLocus M s ↔ (M.presheaf.Γgerm x).hom s ∉ maximalSmul M x :=
  Iff.rfl

/-- The zero section vanishes everywhere. -/
@[simp] theorem nonvanishingLocus_zero (M : X.Modules) :
    nonvanishingLocus M (0 : Γ(M, ⊤)) = ∅ := by
  ext x
  simp only [mem_nonvanishingLocus_iff, Set.mem_empty_iff_false, iff_false, not_not, map_zero]
  exact Submodule.zero_mem _

/-- A section whose germ at `x` vanishes does not belong to its own nonvanishing locus. -/
theorem Γgerm_ne_zero_of_mem_nonvanishingLocus {M : X.Modules} {s : Γ(M, ⊤)} {x : X}
    (hx : x ∈ nonvanishingLocus M s) : (M.presheaf.Γgerm x).hom s ≠ 0 :=
  fun h ↦ hx (h ▸ Submodule.zero_mem _)

/-- A sum of sections can only fail to vanish where one of the summands does. -/
theorem nonvanishingLocus_add_subset (M : X.Modules) (s t : Γ(M, ⊤)) :
    nonvanishingLocus M (s + t) ⊆ nonvanishingLocus M s ∪ nonvanishingLocus M t := by
  intro x hx
  by_contra hc
  simp only [Set.mem_union, not_or, mem_nonvanishingLocus_iff, not_not] at hc
  exact hx (map_add (M.presheaf.Γgerm x).hom s t ▸ Submodule.add_mem _ hc.1 hc.2)

/-- For `r ∈ Γ(X, 𝒪_X)`, the nonvanishing locus of `r • s` is the intersection of the basic open of
`r` with that of `s`. -/
theorem nonvanishingLocus_smul (M : X.Modules) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    nonvanishingLocus M (r • s) = ↑(X.basicOpen r) ∩ nonvanishingLocus M s := by
  ext x
  have hb : x ∈ X.basicOpen r ↔ IsUnit ((X.presheaf.Γgerm x).hom r) := X.mem_basicOpen_top r x
  rw [mem_nonvanishingLocus_iff, Γgerm_smul, Set.mem_inter_iff, SetLike.mem_coe, hb,
    mem_nonvanishingLocus_iff, smul_mem_maximalSmul_iff, not_or, not_not]

/-- The nonvanishing locus is invariant under isomorphisms of modules. -/
theorem nonvanishingLocus_congr (e : M ≅ N) (s : Γ(M, ⊤)) :
    nonvanishingLocus N (e.hom.app ⊤ s) = nonvanishingLocus M s := by
  ext x
  rw [mem_nonvanishingLocus_iff, mem_nonvanishingLocus_iff, ← mapFun_Γgerm,
    mem_maximalSmul_mapFun_iff]

/-! ### Ampleness -/

/-- Ampleness for a family `pow` of modules in the place of the tensor powers of an invertible
module ([Stacks, Tag 01PS]): `X` is quasi-compact, and every point lies in an affine open which is
the nonvanishing locus of a global section of `pow n` for some `n ≥ 1`. -/
def IsAmpleForPowers (X : Scheme.{u}) (pow : ℤ → X.Modules) : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(pow (n : ℤ), ⊤), ∃ U : X.Opens,
    (U : Set X) = nonvanishingLocus (pow (n : ℤ)) s ∧ x ∈ U ∧ IsAffineOpen U

/-- `IsAmpleForPowers`, unfolded. -/
theorem isAmpleForPowers_iff (X : Scheme.{u}) (pow : ℤ → X.Modules) :
    IsAmpleForPowers X pow ↔ CompactSpace X ∧ ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : Γ(pow (n : ℤ), ⊤), ∃ U : X.Opens,
        (U : Set X) = nonvanishingLocus (pow (n : ℤ)) s ∧ x ∈ U ∧ IsAffineOpen U :=
  Iff.rfl

/-- A scheme with an ample family of powers is quasi-compact. -/
theorem IsAmpleForPowers.compactSpace {X : Scheme.{u}} {pow : ℤ → X.Modules}
    (h : IsAmpleForPowers X pow) : CompactSpace X := h.1

/-- Every point of `X` lies in an affine open which is the nonvanishing locus of a global section of
a positive power. -/
theorem IsAmpleForPowers.exists_affine_nonvanishingLocus {X : Scheme.{u}} {pow : ℤ → X.Modules}
    (h : IsAmpleForPowers X pow) (x : X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(pow (n : ℤ), ⊤), ∃ U : X.Opens,
      (U : Set X) = nonvanishingLocus (pow (n : ℤ)) s ∧ x ∈ U ∧ IsAffineOpen U := h.2 x

end DCAG.Ample
