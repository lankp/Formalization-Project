/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineNonvanishing/Sum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# The nonvanishing locus of a sum of two global sections

For global sections `u` and `v` of an invertible module on a scheme `X`, if `X_u` and `X_v` are
affine, then so is `X_{u + v}`.

## Main results

* `DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_add_le`: `X_{u + v} ⊆ X_u ∪ X_v`.
* `DCAG.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_add`: `X_u ∖ X_v ⊆ X_{u + v}`.
* `AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_smul_eq`: if `h • w = u` on
  an open `T ⊆ X_w`, then the basic open of `h` is `X_u ∩ T`.
* `AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_add`: the statement above.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01QF](https://stacks.math.columbia.edu/tag/01QF)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)

universe u

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : RingedSpace.{u, u}} (M : SheafOfModules.{u} (structureSheafRing X))

/-- The germ of the restriction of a global section is the germ of the section. -/
theorem germ_eval_sectionsOfTop (m : M.val.obj (op (⊤ : Opens X.carrier)))
    (T : Opens X.carrier) {x : X.carrier} (hx : x ∈ T) :
    grpGerm X M.val x T hx ((sectionsOfTop M m).eval (op T))
      = grpGerm X M.val x ⊤ (Opens.mem_top x) m :=
  TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.val.presheaf
    (homOfLE (le_top (a := T))) x hx m

/-- Restriction of global sections is additive. -/
theorem eval_sectionsOfTop_add (T : Opens X.carrier)
    (m m' : M.val.obj (op (⊤ : Opens X.carrier))) :
    (sectionsOfTop M (m + m')).eval (op T)
      = (sectionsOfTop M m).eval (op T) + (sectionsOfTop M m').eval (op T) :=
  map_add (ConcreteCategory.hom (M.val.presheaf.map (homOfLE (le_top (a := T))).op)) m m'

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of `u + v` is contained in the union of those of `u` and `v`. -/
theorem nonvanishingLocus_sectionsOfTop_add_le
    (u v : M.val.obj (op (⊤ : Opens X.carrier))) :
    nonvanishingLocus M (sectionsOfTop M (u + v)) ⊆
      nonvanishingLocus M (sectionsOfTop M u) ∪ nonvanishingLocus M (sectionsOfTop M v) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hu, hv⟩ := hcon
  rw [mem_nonvanishingLocus_sectionsOfTop_iff] at hx
  simp only [mem_nonvanishingLocus_sectionsOfTop_iff, not_not] at hu hv
  exact hx (by rw [map_add]; exact Submodule.add_mem _ hu hv)

/-- A point in the nonvanishing locus of `u` and not in that of `v` is in that of `u + v`. -/
theorem mem_nonvanishingLocus_sectionsOfTop_add
    (u v : M.val.obj (op (⊤ : Opens X.carrier))) {x : X.carrier}
    (hu : x ∈ nonvanishingLocus M (sectionsOfTop M u))
    (hv : x ∉ nonvanishingLocus M (sectionsOfTop M v)) :
    x ∈ nonvanishingLocus M (sectionsOfTop M (u + v)) := by
  rw [mem_nonvanishingLocus_sectionsOfTop_iff] at hu ⊢
  rw [mem_nonvanishingLocus_sectionsOfTop_iff, not_not] at hv
  rw [map_add]
  exact notMem_maximalIdeal_smul_top_add _ _ hu hv

end RingedSpace

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules

variable {X : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property M]

/-- Let `h` be a function on an open `T ⊆ X_w` with `h • w = u` on `T`. A point of `T` is in the
basic open of `h` if and only if it is in `X_u`. -/
theorem mem_basicOpen_iff_of_smul_eq
    (T : _root_.TopologicalSpace.Opens X.carrier)
    (u w : M.val.obj (op (⊤ : _root_.TopologicalSpace.Opens X.carrier)))
    (hT : T ≤ nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M w))
    (h : X.presheaf.obj (op T))
    (hh : h • (sectionsOfTop M w).eval (op T) = (sectionsOfTop M u).eval (op T))
    {x : X.carrier} (hx : x ∈ T) :
    x ∈ X.basicOpen h ↔
      x ∈ nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M u) := by
  have hwx : grpGerm X.toRingedSpace M.val x ⊤ (Opens.mem_top x) w ∉
      IsLocalRing.maximalIdeal (ringStalk X.toRingedSpace x) •
        (⊤ : Submodule (ringStalk X.toRingedSpace x) (grpStalk X.toRingedSpace M.val x)) :=
    (mem_nonvanishingLocus_sectionsOfTop_iff M w x).mp (hT hx)
  rw [show (x ∈ nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M u)) ↔
      (x ∈ nonvanishingLocus M (sectionsOfTop M u)) from Iff.rfl,
    mem_nonvanishingLocus_sectionsOfTop_iff,
    ← germ_eval_sectionsOfTop M u T hx, ← hh,
      DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul,
    germ_eval_sectionsOfTop M w T hx, smul_notMem_maximalIdeal_smul_top_iff,
    and_iff_left hwx]
  exact (isUnit_ringGerm_iff_mem_basicOpen (X := X.toRingedSpace) h x hx).symm

/-- Let `h` be a function on an open `T ⊆ X_w` with `h • w = u` on `T`. The basic open of `h` is
`X_u ∩ T`. -/
theorem basicOpen_eq_inf_nonvanishingOpen_of_smul_eq
    (T : _root_.TopologicalSpace.Opens X.carrier)
    (u w : M.val.obj (op (⊤ : _root_.TopologicalSpace.Opens X.carrier)))
    (hT : T ≤ nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M w))
    (h : X.presheaf.obj (op T))
    (hh : h • (sectionsOfTop M w).eval (op T) = (sectionsOfTop M u).eval (op T)) :
    X.basicOpen h = nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M u) ⊓ T := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hxT : x ∈ T := X.basicOpen_le h hx
    exact ⟨(mem_basicOpen_iff_of_smul_eq M T u w hT h hh hxT).mp hx, hxT⟩
  · exact (mem_basicOpen_iff_of_smul_eq M T u w hT h hh hx.2).mpr hx.1

/-- If the nonvanishing loci of two global sections of an invertible module are affine, then so is
that of their sum. -/
theorem isAffineOpen_nonvanishingOpen_add
    (u v : M.val.obj (op (⊤ : _root_.TopologicalSpace.Opens X.carrier)))
    (hu : IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M u)))
    (hv : IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M v))) :
    IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M (u + v))) := by
  classical
  set T := nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M (u + v))
  have hbij := bijective_smul_eval_of_le_nonvanishingOpen M (sectionsOfTop M (u + v)) T le_rfl
  have key : ∀ w, IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M (sectionsOfTop M w)) →
      ∃ h : X.presheaf.obj (op T), h • (sectionsOfTop M (u + v)).eval (op T) =
        (sectionsOfTop M w).eval (op T) ∧ IsAffineOpen (X.basicOpen h) := fun w hw ↦ by
    obtain ⟨h, hh⟩ := hbij.surjective ((sectionsOfTop M w).eval (op T))
    replace hh : h • (sectionsOfTop M (u + v)).eval (op T) = (sectionsOfTop M w).eval (op T) := hh
    refine ⟨h, hh, ?_⟩
    rw [basicOpen_eq_inf_nonvanishingOpen_of_smul_eq M _ w (u + v) le_rfl _ hh]
    exact isAffineOpen_inf_nonvanishingOpen M (sectionsOfTop M (u + v)) _ hw
  obtain ⟨h₁, hh₁, ha₁⟩ := key u hu
  obtain ⟨h₂, hh₂, ha₂⟩ := key v hv
  have hsum : h₁ + h₂ = 1 := by
    refine hbij.injective ?_
    change (h₁ + h₂) • _ = (1 : X.presheaf.obj _) • _
    rw [add_smul, hh₁, hh₂, one_smul]
    exact (eval_sectionsOfTop_add M _ u v).symm
  refine AlgebraicGeometry.isAffineOpen_of_isAffineOpen_basicOpen _ {h₁, h₂} ?_ ?_
  · rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    exacts [ha₁, ha₂]

end AlgebraicGeometry.Scheme.Modules
