/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Defs

/-!
# The sections of the sheaf of a Weil divisor

## Main results

* `AlgebraicGeometry.mem_divisorSections_iff`: the sections of $\mathcal{O}_W(D)$.
* `AlgebraicGeometry.existsUnique_germ_eq_of_mem_divisorSections`: if $D \leq 0$, they are regular
  functions.
* `AlgebraicGeometry.divisorSheaf_section_ext`, `AlgebraicGeometry.exists_divisorSheafValues_eq`: a
  section of $\mathcal{O}_W(D)$ over `U` is a rational function on `U` which satisfies the
  condition on `U`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1) and
  Remark 9.5 (1).
-/

public section

open CategoryTheory TopologicalSpace Opposite Order

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

theorem mem_divisorSections_iff {D : AlgebraicCycle W ℤ} {U : W.Opens}
    {s : Γ(W.genericFunctionsSheaf, U)} :
    s ∈ divisorSections D U ↔ IsDivisorSection D U (Scheme.genericValues U s) := Iff.rfl

theorem map_mem_divisorSections_iff {D : AlgebraicCycle W ℤ} {U V : W.Opens} (i : V ⟶ U)
    {s : Γ(W.genericFunctionsSheaf, U)} :
    W.genericFunctionsSheaf.presheaf.map i.op s ∈ divisorSections D V ↔
      IsDivisorSection D V (Scheme.genericValues U s) :=
  ⟨fun h ↦ h.congr fun _ hη ↦ Scheme.genericValues_map i s hη,
    fun h ↦ h.congr fun _ hη ↦ (Scheme.genericValues_map i s hη).symm⟩

/-- **Remark 9.5 (1)** (`rem:vanishing-divisors`), divisors which are at most zero: if $D \leq 0$,
the sections of $\mathcal{O}_W(D)$ are regular functions.

Source statement: "If $D$ is a Weil divisor on $W$ with $D \leq 0$, then
$\mathcal{O}_W(D) \subseteq \mathcal{O}_W$."

The inclusion is one of subsheaves of the sheaf of rational functions: every section of
$\mathcal{O}_W(D)$ over `U` is given by a section of the structure sheaf, which is unique. -/
@[paper Lan26m "rem:vanishing-divisors" "(1, divisors at most zero)"]
theorem existsUnique_germ_eq_of_mem_divisorSections {D : AlgebraicCycle W ℤ} (hD : D ≤ 0)
    {U : W.Opens} {s : Γ(W.genericFunctionsSheaf, U)} (hs : s ∈ divisorSections D U) :
    ∃! r : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U),
      W.presheaf.germ U η.1 hη r = Scheme.genericValues U s η := by
  obtain ⟨r, hr⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg U _).2
    fun x hx _ ↦ IsDivisorSection.orderAt_nonneg hD (mem_divisorSections_iff.1 hs) hx
  exact ⟨r, hr, fun r' hr' ↦ Scheme.eq_of_forall_germ_genericPoints_eq
    fun η hη ↦ (hr' η hη).trans (hr η hη).symm⟩

theorem divisorSubsheaf_obj (D : AlgebraicCycle W ℤ) (U : W.Opens) :
    (divisorSubsheaf D).obj (op U) = divisorSections D U := rfl

/-! ### The sections as rational functions -/

variable {D : AlgebraicCycle W ℤ} {U V : W.Opens}

theorem isDivisorSection_divisorSheafValues (s : Γ(divisorSheaf D, U)) :
    IsDivisorSection D U (divisorSheafValues D U s) :=
  mem_divisorSections_iff.1 (SheafOfModules.Submodule.mem_of_ιModules_app (divisorSubsheaf D) U s)

theorem divisorSheafValues_apply_of_notMem (s : Γ(divisorSheaf D, U)) {η : genericPoints W}
    (hη : η.1 ∉ U) : divisorSheafValues D U s η = 0 :=
  Scheme.genericValues_apply_of_notMem _ hη

theorem divisorSheafValues_smul (r : Γ(W, U)) (s : Γ(divisorSheaf D, U)) {η : genericPoints W}
    (hη : η.1 ∈ U) : divisorSheafValues D U (r • s) η =
      W.presheaf.germ U η.1 hη r * divisorSheafValues D U s η :=
  (congrArg (Scheme.genericValues U · η)
    (Scheme.Modules.Hom.app_smul (SheafOfModules.Submodule.ιModules (divisorSubsheaf D)) r s)).trans
      (Scheme.genericValues_smul r _ hη)

theorem divisorSheafValues_map (i : V ⟶ U) (s : Γ(divisorSheaf D, U)) {η : genericPoints W}
    (hη : η.1 ∈ V) : divisorSheafValues D V ((divisorSheaf D).presheaf.map i.op s) η =
      divisorSheafValues D U s η :=
  (congrArg (Scheme.genericValues V · η) (ConcreteCategory.congr_hom
    ((SheafOfModules.Submodule.ιModules (divisorSubsheaf D)).mapPresheaf.naturality i.op) s)).trans
      (Scheme.genericValues_map i _ hη)

/-- A section of $\mathcal{O}_W(D)$ is determined by its values on the components which meet
`U`. -/
theorem divisorSheaf_section_ext {s t : Γ(divisorSheaf D, U)}
    (h : ∀ η : genericPoints W, η.1 ∈ U → divisorSheafValues D U s η = divisorSheafValues D U t η) :
    s = t := by
  have e : divisorSheafValues D U s = divisorSheafValues D U t := funext fun η ↦ by
    by_cases hη : η.1 ∈ U
    · exact h η hη
    · rw [divisorSheafValues_apply_of_notMem s hη, divisorSheafValues_apply_of_notMem t hη]
  exact Subtype.ext ((Scheme.existsUnique_genericValues_eq fun η hη ↦
    divisorSheafValues_apply_of_notMem s hη).unique rfl e.symm)

/-- Every rational function which satisfies the condition on `U` is a section of
$\mathcal{O}_W(D)$ over `U`. -/
theorem exists_divisorSheafValues_eq {f : W.GenericFunctions} (hf : IsDivisorSection D U f) :
    ∃ s : Γ(divisorSheaf D, U), ∀ η : genericPoints W, η.1 ∈ U →
      divisorSheafValues D U s η = f η := by
  classical
  let g : W.GenericFunctions := fun η ↦ if η.1 ∈ U then f η else 0
  have hg (η : genericPoints W) (hη : η.1 ∈ U) : g η = f η := ite_eq_left hη
  obtain ⟨s, hs, -⟩ := Scheme.existsUnique_genericValues_eq (U := U) (f := g)
    fun η hη ↦ ite_eq_right hη
  exact ⟨⟨s, mem_divisorSections_iff.2 (hs ▸ hf.congr fun η hη ↦ (hg η hη).symm)⟩,
    fun η hη ↦ (congrFun hs η).trans (hg η hη)⟩

end AlgebraicGeometry
