/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic

/-!
# The nonvanishing locus of a section of an invertible module is open

For an invertible module `M` on a scheme `X` and a global section `s`, the set
`X_s = {x ∈ X ∣ s ∉ 𝔪_x M_x}` is open ([Stacks, Tag 01CY]).

## Main definitions

* `DCAG.NonvanishingOpen.triv`, `DCAG.NonvanishingOpen.basis`, `DCAG.NonvanishingOpen.trivTop`: for
  a trivialization of `M` over an open `V`, the function of a section over `W ⊆ V`, the section with
  function `1`, and the function on `V` of a global section.
* `DCAG.NonvanishingOpen.nonvanishingOpen`: the open set `X_s`.

## Main results

* `DCAG.NonvanishingOpen.nonvanishingLocus_inter`: over `V`, the locus `X_s` is the basic open of
  the function of `s`.
* `DCAG.NonvanishingOpen.isOpen_nonvanishingLocus`: `X_s` is open.
* `DCAG.NonvanishingOpen.isAmple_iff_nonvanishingOpen`: ampleness in terms of these open sets.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.ModuleStalk DCAG.SheafOfModules.TensorSheafification

universe u

namespace DCAG.NonvanishingOpen

variable {X : Scheme.{u}} {M : X.Modules} {V : X.Opens}
  (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V)

/-! ### The function of a section -/

/-- The function on `W` of a section of `M` over `W ⊆ V`, for a trivialization of `M` over `V`. -/
noncomputable def triv {W : X.Opens} (h : W ⟶ V) (u : Γ(M, W)) : Γ(X, W) := t.θ W h u

/-- The function of a section commutes with restriction. -/
theorem triv_res {W W' : X.Opens} (h : W ⟶ V) (h' : W' ⟶ W) (h'' : W' ⟶ V) (u : Γ(M, W)) :
    triv t h'' (M.presheaf.map h'.op u) = X.presheaf.map h'.op (triv t h u) :=
  t.θ_naturality h h' u

/-- The function of a section is additive in the section. -/
theorem triv_add {W : X.Opens} (h : W ⟶ V) (u u' : Γ(M, W)) :
    triv t h (u + u') = triv t h u + triv t h u' :=
  (t.θ W h).toLinearMap.map_add u u'

/-- The function of a section is linear in the section. -/
theorem triv_smul {W : X.Opens} (h : W ⟶ V) (a : Γ(X, W)) (u : Γ(M, W)) :
    triv t h (a • u) = a * triv t h u :=
  (t.θ W h).toLinearMap.map_smul a u

/-- The section of `M` over `V` whose function is `1`. -/
noncomputable def basis : Γ(M, V) := t.basis

/-- The function of the basis section is `1`. -/
theorem triv_basis : triv t (𝟙 V) (basis t) = 1 := t.θ_basis

/-- The function of a restriction of the basis section is `1`. -/
theorem triv_res_basis {W : X.Opens} (h : W ⟶ V) :
    triv t h (M.presheaf.map h.op (basis t)) = 1 := t.θ_basisAt h

/-- Every section of `M` over `V` is its function times the basis section. -/
theorem eq_triv_smul_basis (u : Γ(M, V)) : u = triv t (𝟙 V) u • basis t := by
  have h : triv t (𝟙 V) (triv t (𝟙 V) u • basis t) = triv t (𝟙 V) u := by
    rw [triv_smul, triv_basis, mul_one]
  exact (t.θ V (𝟙 V)).injective h.symm

/-! ### The basis section vanishes nowhere -/

/-- An element of the stalk `M_y` is the germ of a section over some `W ⊆ V` whose function is in
the maximal ideal at `y`. -/
def TrivGermMem (y : X) (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y) : Prop :=
  ∃ (W : X.Opens) (hyW : y ∈ W) (h : W ⟶ V) (u : Γ(M, W)),
    (M.presheaf.germ W y hyW).hom u = m ∧
      (X.presheaf.germ W y hyW).hom (triv t h u) ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk y)

/-- The elements of `M_y` with `TrivGermMem` are closed under addition. -/
theorem trivGermMem_add {y : X} {m m' : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y}
    (hm : TrivGermMem t y m) (hm' : TrivGermMem t y m') : TrivGermMem t y (m + m') := by
  obtain ⟨W, hyW, h, u, hu, hmem⟩ := hm
  obtain ⟨W', hyW', h', u', hu', hmem'⟩ := hm'
  have hiW : W ⊓ W' ⟶ W := homOfLE inf_le_left
  have hiW' : W ⊓ W' ⟶ W' := homOfLE inf_le_right
  have hyI : y ∈ W ⊓ W' := ⟨hyW, hyW'⟩
  refine ⟨W ⊓ W', hyI, hiW ≫ h,
    M.presheaf.map hiW.op u + M.presheaf.map hiW'.op u', ?_, ?_⟩
  · rw [map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hu, hu']
  · have e : triv t (hiW ≫ h) (M.presheaf.map hiW.op u + M.presheaf.map hiW'.op u') =
        X.presheaf.map hiW.op (triv t h u) + X.presheaf.map hiW'.op (triv t h' u') := by
      rw [triv_add, triv_res t h hiW (hiW ≫ h) u, triv_res t h' hiW' (hiW ≫ h) u']
    rw [e, map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact add_mem hmem hmem'

/-- A multiple of an element of `M_y` by an element of `𝔪_y` satisfies `TrivGermMem`. -/
theorem trivGermMem_smul {y : X} (hy : y ∈ V) {r : X.presheaf.stalk y}
    (hr : r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y))
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y) : TrivGermMem t y (r • m) := by
  obtain ⟨W, hWV, hyW, u, hu⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf m hy
  obtain ⟨W', hW'W, hyW', a, ha⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf r hyW
  have hiW' : W' ⟶ W := homOfLE hW'W
  refine ⟨W', hyW', hiW' ≫ homOfLE hWV, a • M.presheaf.map hiW'.op u, ?_, ?_⟩
  · rw [germ_smul, TopCat.Presheaf.germ_res_apply, ha, hu]
  · rw [triv_smul, map_mul, ha]
    exact Ideal.mul_mem_right _ _ hr

/-- The germ of the basis section at a point `y` of `V` is not in `𝔪_y M_y`. -/
theorem notMem_maximalSmul_germ_basis {y : X} (hy : y ∈ V) :
    (M.presheaf.germ V y hy).hom (basis t) ∉ maximalSmul M y := by
  intro hmem
  have hmem' : (M.presheaf.germ V y hy).hom (basis t) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
        (⊤ : Submodule (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y)) := hmem
  obtain ⟨W, hyW, h, u, hu, hmaxl⟩ :=
    Submodule.smul_induction_on (p := TrivGermMem t y) hmem'
      (fun _ hr m _ ↦ trivGermMem_smul t hy hr m)
      fun _ _ hm hm' ↦ trivGermMem_add t hm hm'
  obtain ⟨W', hyW', iW, iV, heq⟩ := M.presheaf.germ_eq y hyW hy u (basis t) hu
  have h1 : triv t (iW ≫ h) (M.presheaf.map iW.op u) = X.presheaf.map iW.op (triv t h u) :=
    triv_res t h iW (iW ≫ h) u
  have h2 : triv t (iW ≫ h) (M.presheaf.map iV.op (basis t)) = 1 := triv_res_basis t iV
  have h3 : X.presheaf.map iW.op (triv t h u) = 1 := by rw [← h1, heq, h2]
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf iW y hyW', h3, map_one] at hmaxl
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hmaxl

/-! ### The nonvanishing locus on a trivializing open -/

/-- The function on `V` of a global section of `M`. -/
noncomputable def trivTop (s : Γ(M, ⊤)) : Γ(X, V) :=
  triv t (𝟙 V) (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)

/-- A point `y` of `V` is in `X_s` if and only if the function of `s` is a unit at `y`. -/
theorem mem_nonvanishingLocus_iff_isUnit (s : Γ(M, ⊤)) {y : X} (hy : y ∈ V) :
    y ∈ DCAG.Ample.nonvanishingLocus M s ↔
      IsUnit ((X.presheaf.germ V y hy).hom (trivTop t s)) := by
  have hsV : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = trivTop t s • basis t :=
    eq_triv_smul_basis t _
  have hg : (M.presheaf.Γgerm y).hom s =
      (X.presheaf.germ V y hy).hom (trivTop t s) • (M.presheaf.germ V y hy).hom (basis t) := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) M.presheaf y hy s,
      hsV, germ_smul]
  rw [DCAG.Ample.mem_nonvanishingLocus_iff, hg, smul_mem_maximalSmul_iff, not_or, not_not]
  exact and_iff_left (notMem_maximalSmul_germ_basis t hy)

/-- Over `V`, the nonvanishing locus of `s` is the basic open of the function of `s`. -/
theorem nonvanishingLocus_inter (s : Γ(M, ⊤)) :
    DCAG.Ample.nonvanishingLocus M s ∩ (V : Set X) = (X.basicOpen (trivTop t s) : Set X) := by
  ext y
  constructor
  · rintro ⟨hys, hyV⟩
    exact (X.mem_basicOpen _ y hyV).mpr ((mem_nonvanishingLocus_iff_isUnit t s hyV).mp hys)
  · intro hy
    have hyV : y ∈ V := X.basicOpen_le _ hy
    exact ⟨(mem_nonvanishingLocus_iff_isUnit t s hyV).mpr ((X.mem_basicOpen _ y hyV).mp hy), hyV⟩

/-! ### Openness -/

section Openness

variable (X) (M)

/-- The nonvanishing locus of a global section of an invertible module on a scheme is open ([Stacks,
Tag 01CY]). -/
theorem isOpen_nonvanishingLocus [DCAG.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    IsOpen (DCAG.Ample.nonvanishingLocus M s) := by
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 M
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : X, y ∈ V z := Opens.mem_iSup.mp (hV ▸ Opens.mem_top y)
  obtain ⟨t⟩ := htriv z
  have h := nonvanishingLocus_inter t s
  exact ⟨_, h.symm.subset.trans Set.inter_subset_left, (X.basicOpen _).2, h.subset ⟨hy, hz⟩⟩

/-- The nonvanishing locus of a global section of an invertible module, as an open set. -/
noncomputable def nonvanishingOpen [DCAG.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    X.Opens := ⟨DCAG.Ample.nonvanishingLocus M s, isOpen_nonvanishingLocus X M s⟩

/-- The underlying set of `nonvanishingOpen X M s` is the nonvanishing locus of `s`. -/
@[simp] theorem coe_nonvanishingOpen [DCAG.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    (nonvanishingOpen X M s : Set X) = DCAG.Ample.nonvanishingLocus M s := rfl

/-- A point lies in `nonvanishingOpen X M s` iff it lies in the nonvanishing locus of `s`. -/
theorem mem_nonvanishingOpen [DCAG.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) (y : X) :
    y ∈ nonvanishingOpen X M s ↔ y ∈ DCAG.Ample.nonvanishingLocus M s := Iff.rfl

end Openness

/-! ### Ampleness -/

section Ample

variable (X : Scheme.{u}) (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- An invertible module `L` on a scheme `X` is ample if and only if `X` is quasi-compact and every
point lies in an affine open `X_s`, for a global section `s` of `L^{⊗ n}` with `n ≥ 1`. -/
theorem isAmple_iff_nonvanishingOpen : DCAG.Ample.IsAmple X L ↔ CompactSpace X ∧
    ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(DCAG.Ample.tensorPowModule X L (n : ℤ), ⊤),
      x ∈ nonvanishingOpen X (DCAG.Ample.tensorPowModule X L (n : ℤ)) s ∧
        IsAffineOpen (nonvanishingOpen X (DCAG.Ample.tensorPowModule X L (n : ℤ)) s) := by
  rw [DCAG.Ample.isAmple_iff, DCAG.Ample.isAmpleForPowers_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ exists_congr fun s ↦ ?_
  constructor
  · rintro ⟨U, hU, hxU, hUaff⟩
    obtain rfl : U = nonvanishingOpen X _ s := Opens.ext hU
    exact ⟨hxU, hUaff⟩
  · rintro ⟨hx, haff⟩
    exact ⟨nonvanishingOpen X _ s, rfl, hx, haff⟩

end Ample

end DCAG.NonvanishingOpen
