/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowerBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.Injectivity
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealSheafDataSubmodule

/-!
# Powers of a sheaf of ideals and the submodules they kill

Let `I` be a quasi-coherent sheaf of ideals on a scheme `X`.  Its powers `Iⁿ` are defined with all
opens in `AlgebraicGeometry.idealPower` and with affine opens in
`DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple`; the two agree.  Hence on an affine open `V`
the sections of `Iⁿ` are `I(V)ⁿ`, and the sections of `F` killed by `Iⁿ` are those killed by
`I(V)ⁿ`.

## Main results

* `idealPower_unitSubmodule`: the two powers agree.
* `mem_idealPowerAnnihilator_affineOpen`: the sections killed by `Iⁿ` on an affine open.
* `isQuasicoherent_idealPowerMultiple`: `Iⁿ M` is quasi-coherent for a quasi-coherent module `M`.
* `exists_ideal_pow_smul_inf_eq_ideal`: the Artin-Rees lemma for `I`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YA, 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.IdealPower

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-- The structure sheaf `𝒪_X`, as a sheaf of modules over itself, is quasi-coherent. -/
local instance instIsQuasicoherentStructureModule' (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-! ### The bridge -/

/-- On every open, the power of the ideal of sections of `I` consists of sections of `Iⁿ`. -/
private theorem pow_unitSubmodule_obj_le (I : X.IdealSheafData) (n : ℕ) (V : (Opens X)ᵒᵖ) :
    (show Ideal _ from I.unitSubmodule.toSubmodule.obj V) ^ n ≤
      (idealPowerMultiple I n (structureModule X)).toSubmodule.obj V := by
  obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = V := ⟨V.unop, rfl⟩
  intro a ha
  obtain ⟨a, rfl⟩ : ∃ b : Γ(X, W), b = a := ⟨a, rfl⟩
  refine mem_of_forall_affineOpens (M := structureModule X) _
    (show Γ(structureModule X, W) from a) fun V' hV' ↦ ?_
  rw [obj_idealPow_affineOpen I n V']
  have hle : Ideal.map (X.presheaf.map (homOfLE hV').op).hom
      (show Ideal Γ(X, W) from I.unitSubmodule.toSubmodule.obj (op W)) ≤ I.ideal V' := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h2 := I.unitSubmodule.toSubmodule.map (homOfLE hV').op hx
    rwa [AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine] at h2
  have h1 : (X.presheaf.map (homOfLE hV').op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE hV').op).hom
        ((show Ideal Γ(X, W) from I.unitSubmodule.toSubmodule.obj (op W)) ^ n) :=
    Ideal.mem_map_of_mem _ ha
  rw [Ideal.map_pow] at h1
  exact pow_le_pow_left' hle n h1

/-- The two definitions of `Iⁿ` agree. -/
theorem idealPower_unitSubmodule (I : X.IdealSheafData) (n : ℕ) :
    AlgebraicGeometry.idealPower I.unitSubmodule n
      = idealPowerMultiple I n (structureModule X) := by
  refine le_antisymm (sInf_le (pow_unitSubmodule_obj_le I n)) ?_
  rw [idealPowerMultiple_le_iff]
  intro U
  change _ ≤ (sInf ((fun P : (structureModule X).Submodule ↦ P.toSubmodule) ''
    { K : (structureModule X).Submodule | ∀ V : (Opens X)ᵒᵖ,
      (show Ideal _ from I.unitSubmodule.toSubmodule.obj V) ^ n
        ≤ K.toSubmodule.obj V })).obj (op U.1)
  rw [PresheafOfModules.Submodule.sInf_obj]
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := hP
  have h3 := hQ (op U.1)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine] at h3
  change (I.ideal U ^ n) • (⊤ : Ideal Γ(X, U.1)) ≤ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact h3

/-- The sections of `Iⁿ` over an affine open `V` are `I(V)ⁿ`. -/
theorem obj_idealPower_affineOpen (I : X.IdealSheafData) (n : ℕ) (V : X.affineOpens) :
    (AlgebraicGeometry.idealPower I.unitSubmodule n).toSubmodule.obj (op V.1)
      = (I.ideal V ^ n : Ideal Γ(X, V.1)) := by
  rw [idealPower_unitSubmodule I n]
  exact obj_idealPow_affineOpen I n V

/-- A section of `Iⁿ` over `W` restricts to an element of `I(V)ⁿ` on an affine open `V ⊆ W`. -/
theorem res_mem_idealPower (I : X.IdealSheafData) (n : ℕ) {W : X.Opens} (V : X.affineOpens)
    (hV : V.1 ≤ W) {a : Γ(X, W)}
    (ha : a ∈ (AlgebraicGeometry.idealPower I.unitSubmodule n).toSubmodule.obj (op W)) :
    X.presheaf.map (homOfLE hV).op a ∈ (I.ideal V ^ n : Ideal Γ(X, V.1)) := by
  have h := (AlgebraicGeometry.idealPower I.unitSubmodule n).toSubmodule.map
    (homOfLE hV).op ha
  rwa [obj_idealPower_affineOpen] at h

/-! ### The annihilator subsheaf over an affine open -/

/-- A section of `F` over an affine open `V` is killed by `Iⁿ` if and only if it is killed by
`I(V)ⁿ`. -/
theorem mem_idealPowerAnnihilator_affineOpen (I : X.IdealSheafData) (F : X.Modules) (n : ℕ)
    (V : X.affineOpens) (s : Γ(F, V.1)) :
    s ∈ (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op V.1) ↔
      ∀ a ∈ (I.ideal V ^ n : Ideal Γ(X, V.1)), a • s = 0 := by
  refine (mem_idealPowerAnnihilator I.unitSubmodule F n s).trans ?_
  constructor
  · intro h a ha
    have hmem : a ∈ (AlgebraicGeometry.idealPower I.unitSubmodule n).toSubmodule.obj
        (op V.1) := by rw [obj_idealPower_affineOpen]; exact ha
    have hz : a • F.presheaf.map (homOfLE (le_refl V.1)).op s = 0 :=
      h (op V.1) (homOfLE (le_refl V.1)).op a hmem
    rwa [res_self F s] at hz
  · intro h W f a ha
    obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = W := ⟨W.unop, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ b : Γ(X, W), b = a := ⟨a, rfl⟩
    have hWV : W ≤ V.1 := f.unop.le
    change a • F.presheaf.map (homOfLE hWV).op s = (0 : Γ(F, W))
    refine eq_zero_of_restrict_affineOpens_eq_zero (M := F)
      (a • F.presheaf.map (homOfLE hWV).op s) fun V' hV' ↦ ?_
    have hV'V : V'.1 ≤ V.1 := hV'.trans hWV
    have key : ∀ b ∈ (I.ideal V' ^ n : Ideal Γ(X, V'.1)),
        b • F.presheaf.map (homOfLE hV'V).op s = 0 := by
      intro b hbm
      rw [← map_idealPow I n hV'V, Ideal.map] at hbm
      induction hbm using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨a₀, ha₀, rfl⟩ := hc
        rw [← F.map_smul (homOfLE hV'V) a₀ s, h a₀ ha₀, map_zero]
      | zero => rw [zero_smul]
      | add p q _ _ hp hq => rw [add_smul, hp, hq, add_zero]
      | smul r p _ hp => rw [smul_eq_mul, mul_smul, hp, smul_zero]
    rw [F.map_smul (homOfLE hV') a (F.presheaf.map (homOfLE hWV).op s), res_res F hWV hV' s]
    exact key _ (res_mem_idealPower I n V' hV' ha)

/-- A section killed by `Iⁿ` is killed by `Iᵐ` for `m ≥ n`. -/
theorem idealPowerAnnihilator_monotone
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) (F : X.Modules) {n m : ℕ}
    (h : n ≤ m) :
    idealPowerAnnihilator I F n ≤ idealPowerAnnihilator I F m := by
  have hle : AlgebraicGeometry.idealPower I m ≤ AlgebraicGeometry.idealPower I n :=
    (AlgebraicGeometry.idealPower I).monotone (a := m) (b := n) h
  intro V s hs W f a ha
  exact hs W f a (SheafOfModules.Submodule.le_iff.mp hle W ha)

/-- On an affine open `V` the ideal `I(V)ⁿ` kills the sections killed by `Iⁿ`. -/
theorem idealPow_smul_idealPowerAnnihilator_affineOpen (I : X.IdealSheafData) (F : X.Modules)
    (n : ℕ) (V : X.affineOpens) :
    (I.ideal V ^ n : Ideal Γ(X, V.1)) •
        (show Submodule Γ(X, V.1) Γ(F, V.1) from
          (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op V.1)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.mpr fun a ha s hs ↦ ?_) bot_le
  obtain ⟨s, rfl⟩ : ∃ t : Γ(F, V.1), t = s := ⟨s, rfl⟩
  rw [Submodule.mem_bot]
  exact (mem_idealPowerAnnihilator_affineOpen I F n V s).mp hs a ha

/-! ### Quasi-coherence, and Artin-Rees for ideal-sheaf data -/

/-- For a quasi-coherent module `M` the submodule `Iⁿ M` is quasi-coherent. -/
instance isQuasicoherent_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] :
    (idealPowerMultiple I n M).toSheafOfModules.IsQuasicoherent := by
  rw [idealPowerMultiple_eq_sheafSubmodule I n M]
  exact isQuasicoherent_sheafSubmodule M (idealPowSections I n M)
    (isCompatible_idealPowSections I n M)

/-- The Artin-Rees lemma for a coherent module `F` on a Noetherian scheme, a quasi-coherent
submodule `G` and `I`: `Iⁿ⁻ᶜ (Iᶜ F ∩ G) = Iⁿ F ∩ G` on every affine open, for all `n ≥ c`. -/
theorem exists_ideal_pow_smul_inf_eq_ideal [IsNoetherian X] (F : X.Modules) [F.IsCoherent]
    (G : F.Submodule) [G.toSheafOfModules.IsQuasicoherent] (I : X.IdealSheafData) :
    ∃ c : ℕ, ∀ n : ℕ, c ≤ n → ∀ U : X.affineOpens,
      I.ideal U ^ (n - c) • ((I.ideal U ^ c • (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓
          G.toSubmodule.obj (op U.1)) =
        (I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓ G.toSubmodule.obj (op U.1) := by
  obtain ⟨c, hc⟩ := exists_ideal_pow_smul_inf_eq F G I.unitSubmodule
  refine ⟨c, fun n hn U ↦ ?_⟩
  have h := hc n hn U
  rwa [AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine I U] at h

end DCAG.AlgebraicGeometry.IdealPowerColimit
