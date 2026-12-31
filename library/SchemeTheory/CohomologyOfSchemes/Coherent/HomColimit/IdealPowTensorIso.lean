/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Coherent.HomColimit.SubmoduleKernel
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowTensorSmul

/-!
# The isomorphism `Iᵐ(Iⁿ ⊗ G) ≅ Iⁿ⁺ᵐ G`

Let `X` be a Noetherian scheme, `I` a quasi-coherent sheaf of ideals and `G` a coherent module.  The
multiplication `Iⁿ ⊗ G ⟶ G` maps `Iᵐ(Iⁿ ⊗ G)` onto `Iⁿ⁺ᵐ G`, and its kernel is killed by `Iⁿ`.  By
the Artin-Rees lemma the kernel meets `Iᵐ(Iⁿ ⊗ G)` in zero for large `m`.

## Main definitions

* `idealPowSmulTensorToSmul`: the homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G`.

## Main results

* `epi_idealPowSmulTensorToSmul`: it is an epimorphism.
* `exists_isIso_idealPowSmulTensorToSmul`: it is an isomorphism for large `m`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YA, 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealProduct

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### Quasi-coherence and coherence of `Iⁿ ⊗_{𝒪_X} G` -/

/-- The tensor product of two quasi-coherent modules is quasi-coherent. -/
instance isQuasicoherent_tensorModules (A B : X.Modules) [A.IsQuasicoherent]
    [B.IsQuasicoherent] : (tensorModules A B).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace A B ‹_› ‹_›

/-- On a locally Noetherian scheme `Iⁿ ⊗ G` is coherent for a coherent module `G`. -/
theorem isCoherent_tensorModules_idealPow [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (G : X.Modules) (hG : G.IsCoherent) :
    (tensorModules (idealPow I n) G).IsCoherent :=
  @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace (idealPow I n) G
    (isCoherent_idealPow I n) hG

/-! ### The morphism `Iᵐ(Iⁿ ⊗_{𝒪_X} G) ⟶ I^{n+m} G` -/

/-- The multiplication `Iᵐ(Iⁿ ⊗ G) ⟶ G`. -/
noncomputable abbrev tensorMultipleToModule (I : X.IdealSheafData) (n m : ℕ)
    (G : X.Modules) : idealPowSmul I m (tensorModules (idealPow I n) G) ⟶ G :=
  submoduleι (idealPowerMultiple I m (tensorModules (idealPow I n) G)) ≫
    idealPowTensorToModule I n G

/-- The multiplication maps `Iᵐ(Iⁿ ⊗ G)` into `Iⁿ⁺ᵐ G`. -/
theorem mem_tensorMultipleToModule (I : X.IdealSheafData) (n m : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] (V : X.affineOpens)
    (x : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), V.1)) :
    (tensorMultipleToModule I n m G).app V.1 x ∈
      (idealPowerMultiple I (n + m) G).toSubmodule.obj (op V.1) := by
  have hx : (x.1 : Γ(tensorModules (idealPow I n) G, V.1)) ∈
      I.ideal V ^ m • (⊤ : Submodule Γ(X, V.1) Γ(tensorModules (idealPow I n) G, V.1)) :=
    (idealPowerMultiple_obj_affineOpen I m (tensorModules (idealPow I n) G) V).le x.2
  obtain ⟨k, a, t, ha, hsum⟩ := Submodule.exists_sum_smul_of_mem_smul
    (M := Γ(tensorModules (idealPow I n) G, V.1)) hx
  have hmem : ∀ j : Fin k, (idealPowTensorToModule I n G).app V.1 (t j) ∈
      I.ideal V ^ n • (⊤ : Submodule Γ(X, V.1) Γ(G, V.1)) := fun j ↦
    (idealPowerMultiple_obj_affineOpen I n G V).le
      ((val_idealPowTensorToSmul_app I n G V.1 (t j)) ▸
        ((idealPowTensorToSmul I n G).app V.1 (t j)).2)
  rw [idealPowerMultiple_obj_affineOpen I (n + m) G V]
  have hgoal : (tensorMultipleToModule I n m G).app V.1 x
      = ∑ j, a j • (idealPowTensorToModule I n G).app V.1 (t j) := by
    change (idealPowTensorToModule I n G).app V.1 (x.1) = _
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Scheme.Modules.Hom.app_smul _ _ _
  rw [hgoal]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hterm : a j • (idealPowTensorToModule I n G).app V.1 (t j) ∈
      I.ideal V ^ m • (I.ideal V ^ n • (⊤ : Submodule Γ(X, V.1) Γ(G, V.1))) :=
    Submodule.smul_mem_smul (ha j) (hmem j)
  rwa [← Submodule.smul_assoc, Ideal.smul_eq_mul, ← pow_add, Nat.add_comm m n] at hterm

/-- The homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` given by multiplication. -/
noncomputable def idealPowSmulTensorToSmul (I : X.IdealSheafData) (n m : ℕ)
    (G : X.Modules) [G.IsQuasicoherent] :
    idealPowSmul I m (tensorModules (idealPow I n) G) ⟶ idealPowSmul I (n + m) G :=
  factorThruOfForallAffineOpens (idealPowerMultiple I (n + m) G)
    (tensorMultipleToModule I n m G) (mem_tensorMultipleToModule I n m G)

/-- The values of `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` as sections of `G` are those of the multiplication. -/
theorem val_idealPowSmulTensorToSmul_app (I : X.IdealSheafData) (n m : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] (V : X.Opens)
    (z : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), V)) :
    (((idealPowSmulTensorToSmul I n m G).app V z).1 : Γ(G, V)) =
      (tensorMultipleToModule I n m G).app V z := rfl

/-! ### The morphism is an epimorphism -/

/-- Every point of an open `W` has an affine open neighbourhood in `W`. -/
private theorem exists_affineOpen_mem_le (W : X.Opens) {p : X} (hp : p ∈ W) :
    ∃ V : X.affineOpens, p ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hpV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show p ∈ (W : Set X) from hp) W.isOpen
  exact ⟨⟨V, hVaff⟩, hpV, hVW⟩

/-- For `b ∈ I(V)ⁿ` and `c ∈ I(V)ᵐ`, the section `(b c) y` of `G` is the image of a section of
`Iᵐ(Iⁿ ⊗ G)`. -/
theorem exists_preimage_mul_smul (I : X.IdealSheafData) (n m : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] (V : X.affineOpens) {b c : Γ(X, V.1)} (hb : b ∈ I.ideal V ^ n)
    (hc : c ∈ I.ideal V ^ m) (y : Γ(G, V.1)) :
    ∃ z : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), V.1),
      (tensorMultipleToModule I n m G).app V.1 z = (b * c) • y := by
  have hb' : b ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V.1) :=
    (obj_idealPow_affineOpen I n V).ge hb
  obtain ⟨pt, hpt⟩ : ∃ pt : Γ(tensorModules (idealPow I n) G, V.1),
      DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace (idealPow I
      n) G (op V.1)
        ((⟨b, hb'⟩ : Γ(idealPow I n, V.1)) ⊗ₜ[X.presheaf.obj (op V.1)] y) = pt := ⟨_, rfl⟩
  have hval : (idealPowTensorToModule I n G).app V.1 pt = b • y :=
    (congrArg (ConcreteCategory.hom ((idealPowTensorToModule I n G).app V.1)) hpt).symm.trans
      (smulToModule_app_toTensorSheafSection (idealPowInclusion I n) G V.1 ⟨b, hb'⟩ y b rfl)
  have hmem : c • pt ∈ I.ideal V ^ m •
      (⊤ : Submodule Γ(X, V.1) Γ(tensorModules (idealPow I n) G, V.1)) :=
    Submodule.smul_mem_smul hc Submodule.mem_top
  refine ⟨⟨_, (idealPowerMultiple_obj_affineOpen I m
    (tensorModules (idealPow I n) G) V).ge hmem⟩, ?_⟩
  refine Eq.trans (Scheme.Modules.Hom.app_smul (idealPowTensorToModule I n G) c pt) ?_
  refine Eq.trans (congrArg (fun w : Γ(G, V.1) ↦ c • w) hval) ?_
  exact (smul_smul c b y).trans (congrArg (fun r : Γ(X, V.1) ↦ r • y) (mul_comm c b))

/-- On an affine open `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is surjective on sections. -/
theorem exists_preimage_idealPowSmulTensorToSmul (I : X.IdealSheafData) (n m : ℕ)
    (G : X.Modules) [G.IsQuasicoherent] (V : X.affineOpens)
    (y : Γ(idealPowSmul I (n + m) G, V.1)) :
    ∃ z, (idealPowSmulTensorToSmul I n m G).app V.1 z = y := by
  have hle : I.ideal V ^ (n + m) • (⊤ : Submodule Γ(X, V.1) Γ(G, V.1)) ≤
      LinearMap.range (QcohLimits.appₗ (tensorMultipleToModule I n m G) V.1) := by
    refine Submodule.smul_le.mpr fun r hr y' _ ↦ ?_
    refine Submodule.mul_induction_on
      (show r ∈ I.ideal V ^ n * I.ideal V ^ m from pow_add (I.ideal V) n m ▸ hr)
      (fun b hb c hc ↦ exists_preimage_mul_smul I n m G V hb hc y')
      fun u v hu hv ↦ ?_
    rw [add_smul]
    exact Submodule.add_mem _ hu hv
  obtain ⟨z, hz⟩ := hle ((idealPowerMultiple_obj_affineOpen I (n + m) G V).le y.2)
  exact ⟨z, Subtype.ext ((val_idealPowSmulTensorToSmul_app I n m G V.1 z).trans hz)⟩

/-- For a quasi-coherent module `G` the homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is an epimorphism. -/
theorem epi_idealPowSmulTensorToSmul (I : X.IdealSheafData) (n m : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] : Epi (idealPowSmulTensorToSmul I n m G) := by
  have hepi : @Epi (SheafOfModules.{u} X.ringCatSheaf) _ _ _
      (idealPowSmulTensorToSmul I n m G) := by
    refine DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections _ fun W t p hp ↦ ?_
    obtain ⟨V, hpV, hVW⟩ := exists_affineOpen_mem_le W hp
    obtain ⟨z, hz⟩ := exists_preimage_idealPowSmulTensorToSmul I n m G V
      ((idealPowSmul I (n + m) G).val.map (homOfLE hVW).op t)
    exact ⟨V, hVW, hpV, z, hz⟩
  exact ⟨fun g₁ g₂ h ↦ hepi.left_cancellation g₁ g₂ h⟩

/-! ### The kernel of multiplication of sections -/

/-- The kernel of `Iⁿ ⊗ G ⟶ Iⁿ G`. -/
noncomputable abbrev tensorKer (I : X.IdealSheafData) (n : ℕ) (G : X.Modules) :
    (tensorModules (idealPow I n) G).Submodule :=
  SheafOfModules.Submodule.ker (idealPowTensorToSmul I n G)

/-- On an affine open `V` the ideal `I(V)ⁿ` kills the sections of the kernel of `Iⁿ ⊗ G ⟶ Iⁿ G`. -/
theorem eq_zero_of_mem_idealPow_smul_tensorKer (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) (V : X.affineOpens) {x : Γ(tensorModules (idealPow I n) G, V.1)}
    (hx : x ∈ I.ideal V ^ n •
      (show Submodule Γ(X, V.1) Γ(tensorModules (idealPow I n) G, V.1) from
        (tensorKer I n G).toSubmodule.obj (op V.1))) : x = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha k hk ↦ ?_) fun u v hu hv ↦ ?_
  · exact smul_eq_zero_of_idealPowTensorToSmul_eq_zero I n G
      ((obj_idealPow_affineOpen I n V).ge ha) hk
  · rw [hu, hv, add_zero]

/-- A section of `Iᵐ(Iⁿ ⊗ G)` with image zero in `Iⁿ⁺ᵐ G` lies in the kernel of `Iⁿ ⊗ G ⟶ Iⁿ G`. -/
theorem mem_tensorKer_of_app_eq_zero (I : X.IdealSheafData) (n m : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] (V : X.Opens)
    (z : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), V))
    (hz : (idealPowSmulTensorToSmul I n m G).app V z = 0) :
    (z.1 : Γ(tensorModules (idealPow I n) G, V)) ∈ (tensorKer I n G).toSubmodule.obj (op V) := by
  have h1 : ((idealPowSmulTensorToSmul I n m G).app V z).1 = (0 : Γ(G, V)) :=
    congrArg (fun w : Γ(idealPowSmul I (n + m) G, V) ↦ (w.1 : Γ(G, V))) hz
  exact Subtype.ext ((val_idealPowTensorToSmul_app I n G V z.1).trans h1)

/-! ### The morphism is a monomorphism for large `m` -/

/-- For large `m` the homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is injective on the sections over affine
opens. -/
theorem exists_eq_zero_of_app_eq_zero_affine [IsNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (G : X.Modules) [G.IsQuasicoherent] (hG : G.IsCoherent) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → ∀ (V : X.affineOpens)
      (z : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), V.1)),
      (idealPowSmulTensorToSmul I n m G).app V.1 z = 0 → z = 0 := by
  let : (tensorModules (idealPow I n) G).IsCoherent :=
    isCoherent_tensorModules_idealPow I n G hG
  obtain ⟨c, hc⟩ := exists_ideal_pow_smul_inf_eq_ideal (tensorModules (idealPow I n) G)
    (tensorKer I n G) I
  refine ⟨c + n, fun m hm V z hz ↦ ?_⟩
  have hcm : c ≤ m := by lia
  have hnm : n ≤ m - c := by lia
  have hzm : (z.1 : Γ(tensorModules (idealPow I n) G, V.1)) ∈
      I.ideal V ^ m • (⊤ : Submodule Γ(X, V.1) Γ(tensorModules (idealPow I n) G, V.1)) :=
    (idealPowerMultiple_obj_affineOpen I m (tensorModules (idealPow I n) G) V).le z.2
  exact Subtype.ext (eq_zero_of_mem_idealPow_smul_tensorKer I n G V
    (Submodule.smul_mono (Ideal.pow_le_pow_right hnm) inf_le_right
      ((hc m hcm V).ge ⟨hzm, mem_tensorKer_of_app_eq_zero I n m G V.1 z hz⟩)))

/-- For large `m` the homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is injective on sections. -/
theorem exists_eq_zero_of_app_eq_zero [IsNoetherian X] (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) [G.IsQuasicoherent] (hG : G.IsCoherent) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → ∀ (W : X.Opens)
      (z : Γ(idealPowSmul I m (tensorModules (idealPow I n) G), W)),
      (idealPowSmulTensorToSmul I n m G).app W z = 0 → z = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_zero_of_app_eq_zero_affine I n G hG
  refine ⟨c, fun m hm W z hz ↦ eq_zero_of_locally_zero z fun p hp ↦ ?_⟩
  obtain ⟨V, hpV, hVW⟩ := exists_affineOpen_mem_le W hp
  refine ⟨V, hVW, hpV, hc m hm V _ ?_⟩
  refine Eq.trans (app_naturality (idealPowSmulTensorToSmul I n m G) hVW z).symm ?_
  rw [hz]
  exact map_zero _

/-- For large `m` the homomorphism `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is a monomorphism. -/
theorem exists_mono_idealPowSmulTensorToSmul [IsNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (G : X.Modules) [G.IsQuasicoherent] (hG : G.IsCoherent) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → Mono (idealPowSmulTensorToSmul I n m G) := by
  obtain ⟨c, hc⟩ := exists_eq_zero_of_app_eq_zero I n G hG
  refine ⟨c, fun m hm ↦ ?_⟩
  have hinj : ∀ ⦃U : (X.Opens)ᵒᵖ⦄, Function.Injective
      (PresheafOfModules.Hom.app (idealPowSmulTensorToSmul I n m G).val U) := by
    intro U a b hab
    obtain ⟨W, rfl⟩ : ∃ W' : X.Opens, op W' = U := ⟨U.unop, rfl⟩
    refine sub_eq_zero.mp (hc m hm W (a - b) ?_)
    refine Eq.trans (map_sub (ConcreteCategory.hom
      ((idealPowSmulTensorToSmul I n m G).app W)) a b) ?_
    exact sub_eq_zero.mpr hab
  have hmono : @Mono (SheafOfModules.{u} X.ringCatSheaf) _ _ _
      (idealPowSmulTensorToSmul I n m G) :=
    Functor.mono_of_mono_map (SheafOfModules.forget X.ringCatSheaf)
      (PresheafOfModules.mono_of_injective hinj)
  exact ⟨fun g₁ g₂ e ↦ hmono.right_cancellation g₁ g₂ e⟩

/-! ### The isomorphism -/

/-- For a coherent module `G` on a Noetherian scheme, `Iᵐ(Iⁿ ⊗ G) ⟶ Iⁿ⁺ᵐ G` is an isomorphism for
large `m`. -/
theorem exists_isIso_idealPowSmulTensorToSmul [IsNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (G : X.Modules) [G.IsQuasicoherent] (hG : G.IsCoherent) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → IsIso (idealPowSmulTensorToSmul I n m G) := by
  obtain ⟨c, hc⟩ := exists_mono_idealPowSmulTensorToSmul I n G hG
  refine ⟨c, fun m hm ↦ ?_⟩
  have := hc m hm
  have := epi_idealPowSmulTensorToSmul I n m G
  exact isIso_of_mono_of_epi _

end DCAG.AlgebraicGeometry.IdealPowerColimit

end
