/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowerSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberColimit.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple

/-!
# Sections of a power of an ideal times a module

Let `I` be a quasi-coherent sheaf of ideals on a scheme `X` and `M` a sheaf of modules. The subsheaf
`I ^ n • M` is the least one that contains `I(U) ^ n • Γ(M, U)` for every affine open `U`. If `M` is
quasi-coherent, its sections over `U` are `I(U) ^ n • Γ(M, U)`.

## Main results

* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple_obj_affineOpen`: the sections of `I ^ n • M`
  over an affine open.
* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple_obj_eq_top_of_disjoint_support`: `I ^ n • M`
  is `M` over an open disjoint from the support of `I`.
* `DCAG.AlgebraicGeometry.IdealPower.mem_of_forall_affineOpens`: a section lies in a subsheaf if it
  does so on affine opens.
* `DCAG.AlgebraicGeometry.IdealPower.eq_zero_of_restrict_affineOpens_eq_zero`: a section is zero if
  it is zero on affine opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.IdealPower

variable {X : Scheme.{u}}

/-! ### Locality on the affine opens -/

/-- Every point of an open `W` lies in an affine open contained in `W`. -/
private theorem exists_affineOpen_le_of_mem {W : X.Opens} {x : X} (hx : x ∈ W) :
    ∃ (V : X.affineOpens) (_ : V.1 ≤ W), x ∈ V.1 := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  exact ⟨⟨V, hV⟩, hVW, hxV⟩

/-- Membership in a subsheaf of a sheaf of modules is local on the affine opens: a section whose
restriction to every affine open contained in `W` lies in the subsheaf lies in it over `W`. -/
theorem mem_of_forall_affineOpens {M : X.Modules} (Q : M.Submodule) {W : X.Opens}
    (s : Γ(M, W))
    (h : ∀ (V : X.affineOpens) (hV : V.1 ≤ W),
      M.presheaf.map (homOfLE hV).op s ∈ Q.toSubmodule.obj (op V.1)) :
    s ∈ Q.toSubmodule.obj (op W) := by
  refine Q.isSheaf (X := op W) s ?_
  intro x hx
  obtain ⟨V, hVW, hxV⟩ := exists_affineOpen_le_of_mem hx
  exact ⟨V, homOfLE hVW, h V hVW, hxV⟩

/-- A section of a sheaf of modules which vanishes on an open neighbourhood of each point of its
domain vanishes. -/
theorem eq_zero_of_locally_zero {M : X.Modules} {W : X.Opens} (s : Γ(M, W))
    (h : ∀ x ∈ W, ∃ (V : X.Opens) (hV : V ≤ W),
      x ∈ V ∧ M.presheaf.map (homOfLE hV).op s = 0) :
    s = 0 := by
  choose V hV hx hs using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun x : W ↦ V x.1 x.2) W
    (fun x ↦ homOfLE (hV x.1 x.2)) (fun x h ↦ Opens.mem_iSup.2 ⟨⟨x, h⟩, hx x h⟩) s 0
    fun x ↦ (hs x.1 x.2).trans (map_zero _).symm

/-- A section of a sheaf of modules vanishing on every affine open contained in its domain
vanishes. -/
theorem eq_zero_of_restrict_affineOpens_eq_zero {M : X.Modules} {W : X.Opens} (s : Γ(M, W))
    (h : ∀ (V : X.affineOpens) (hV : V.1 ≤ W), M.presheaf.map (homOfLE hV).op s = 0) :
    s = 0 :=
  eq_zero_of_locally_zero s fun x hx ↦ by
    obtain ⟨V, hVW, hxV⟩ := exists_affineOpen_le_of_mem hx
    exact ⟨V, hVW, hxV, h V hVW⟩

/-! ### The affine-local family `I(U) ^ n • Γ(M, U)` -/

/-- The submodule `I(U) ^ n • Γ(M, U)` of the sections of `M` over an affine open `U`. -/
noncomputable def idealPowSections (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    (U : X.affineOpens) : Submodule Γ(X, U.1) Γ(M, U.1) :=
  I.ideal U ^ n • ⊤

/-- `idealPowSections I n M U` is the submodule `I(U) ^ n • ⊤` of `Γ(M, U)`. -/
@[simp]
theorem idealPowSections_def (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    (U : X.affineOpens) :
    idealPowSections I n M U = I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) :=
  rfl

/-- The restriction of the `n`-th power of the ideal of a larger affine open generates the
`n`-th power of the ideal of a smaller one. -/
theorem map_idealPow (I : X.IdealSheafData) (n : ℕ) {U W : X.affineOpens} (h : W.1 ≤ U.1) :
    Ideal.map (X.presheaf.map (homOfLE h).op).hom (I.ideal U ^ n) = I.ideal W ^ n := by
  rw [Ideal.map_pow]
  exact congrArg (· ^ n) (I.map_ideal (show W ≤ U from h))

/-- Restriction carries the `n`-th power of the ideal of an affine open into the `n`-th power of
the ideal of a smaller affine open. -/
theorem res_mem_idealPow (I : X.IdealSheafData) (n : ℕ) {U W : X.affineOpens} (h : W.1 ≤ U.1)
    {a : Γ(X, U.1)} (ha : a ∈ I.ideal U ^ n) :
    (X.presheaf.map (homOfLE h).op) a ∈ I.ideal W ^ n :=
  map_idealPow I n h ▸ Ideal.mem_map_of_mem _ ha

/-- The restriction of a section of `I ^ n`, times any section of `M`, is in the span of the
restrictions of the sections of `I ^ n M`. -/
private theorem res_smul_mem_span_idealPowSections (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] {U W : X.affineOpens} (h : W.1 ≤ U.1) {b' : Γ(X, U.1)}
    (hb' : b' ∈ I.ideal U ^ n) (y : Γ(M, W.1)) :
    (X.presheaf.map (homOfLE h).op).hom b' • y ∈ Submodule.span Γ(X, W.1)
      ((M.presheaf.map (homOfLE h).op) '' (idealPowSections I n M U)) := by
  have hy : y ∈ Submodule.span Γ(X, W.1)
      (Set.range (M.presheaf.map (homOfLE h).op)) := by
    rw [span_range_restrict_eq_top M U.2 W.2 h]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    refine Submodule.subset_span ⟨b' • x, ?_, ?_⟩
    · exact Submodule.smul_mem_smul hb' Submodule.mem_top
    · exact M.map_smul (homOfLE h) b' x
  | zero => simp
  | add p q _ _ hp hq => simpa [smul_add] using Submodule.add_mem _ hp hq
  | smul r p _ hp =>
    rw [smul_comm]
    exact Submodule.smul_mem _ _ hp

/-- For a quasi-coherent `M` the family `U ↦ I(U) ^ n • Γ(M, U)` is compatible: on a smaller
affine open it is generated by the restrictions of its sections on a larger one. -/
theorem isCompatible_idealPowSections (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] : IsCompatible M (idealPowSections I n M) := by
  intro U W h
  refine le_antisymm ?_ ?_
  · rw [idealPowSections, Submodule.smul_le]
    intro a ha
    rw [← map_idealPow I n h, Ideal.map] at ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨b', hb', rfl⟩ := hb
      exact fun y _ ↦ res_smul_mem_span_idealPowSections I n M h hb' y
    | zero => intro y _; simp
    | add p q _ _ hp hq =>
      intro y hy
      simpa [add_smul] using Submodule.add_mem _ (hp y hy) (hq y hy)
    | smul r p _ hp =>
      intro y hy
      rw [smul_eq_mul, mul_smul]
      exact Submodule.smul_mem _ _ (hp y hy)
  · rw [Submodule.span_le]
    rintro y ⟨z, hz, rfl⟩
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha x _
      rw [M.map_smul (homOfLE h) a x]
      exact Submodule.smul_mem_smul (res_mem_idealPow I n h ha) Submodule.mem_top
    · intro p q hp hq
      simpa using Submodule.add_mem _ hp hq

/-! ### The sections of `I ^ n • M` -/

/-- For a quasi-coherent `M` the subsheaf `I ^ n • M` is the subsheaf cut out by the family
`U ↦ I(U) ^ n • Γ(M, U)`. -/
theorem idealPowerMultiple_eq_sheafSubmodule (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] :
    idealPowerMultiple I n M =
      sheafSubmodule M (idealPowSections I n M) (isCompatible_idealPowSections I n M) := by
  refine le_antisymm ?_ ?_
  · rw [idealPowerMultiple_le_iff]
    intro U
    rw [obj_sheafSubmodule]
    exact le_rfl
  · change sheafSubmodule M (idealPowSections I n M) _ ≤ sInf _
    refine le_sInf fun Q hQ W s hs ↦ ?_
    obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = W := ⟨W.unop, rfl⟩
    exact mem_of_forall_affineOpens Q s fun V hV ↦ hQ V (hs V hV)

/-- For a quasi-coherent `M` and an affine open `U`, the sections of `I ^ n • M` over `U` are
`I(U) ^ n • Γ(M, U)`. -/
theorem idealPowerMultiple_obj_affineOpen (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] (U : X.affineOpens) :
    (idealPowerMultiple I n M).toSubmodule.obj (op U.1) =
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) := by
  rw [idealPowerMultiple_eq_sheafSubmodule I n M, obj_sheafSubmodule, idealPowSections_def]

/-! ### Away from the support of the ideal -/

/-- An affine open disjoint from the support of an ideal sheaf carries the unit ideal. -/
theorem ideal_eq_top_of_disjoint_support (I : X.IdealSheafData) {V : X.affineOpens}
    (h : Disjoint (V.1 : Set X) (I.support : Set X)) : I.ideal V = ⊤ := by
  have hempty : X.zeroLocus (U := V.1) (I.ideal V : Set Γ(X, V.1)) ∩ (V.1 : Set X) = ∅ := by
    rw [← I.coe_support_inter V]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.disjoint_left.mp h hx.2 hx.1
  have himg : V.2.fromSpec.base ''
      PrimeSpectrum.zeroLocus (I.ideal V : Set Γ(X, V.1)) = ∅ := by
    rw [V.2.fromSpec_image_zeroLocus]
    exact hempty
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp himg)

/-- Over an open disjoint from the support of `I` the subsheaf `I ^ n • M` is all of `M`. -/
theorem idealPowerMultiple_obj_eq_top_of_disjoint_support (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) {W : X.Opens} (hW : Disjoint (W : Set X) (I.support : Set X))
    {V : X.Opens} (hV : V ≤ W) :
    (idealPowerMultiple I n M).toSubmodule.obj (op V) = ⊤ := by
  refine eq_top_iff.mpr fun s _ ↦ ?_
  refine mem_of_forall_affineOpens _ s fun V' hV' ↦ ?_
  have hdisj : Disjoint (V'.1 : Set X) (I.support : Set X) :=
    Set.disjoint_of_subset_left (fun _ hx ↦ hV (hV' hx)) hW
  refine le_idealPowerMultiple_obj I n M V' ?_
  have htop : I.ideal V' ^ n • (⊤ : Submodule Γ(X, V'.1) Γ(M, V'.1)) = ⊤ := by
    rw [ideal_eq_top_of_disjoint_support I hdisj, ← Ideal.one_eq_top, one_pow,
      Ideal.one_eq_top, Submodule.top_smul]
  rw [htop]
  exact Submodule.mem_top

end DCAG.AlgebraicGeometry.IdealPower
