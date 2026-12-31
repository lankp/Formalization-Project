/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAdicSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer

/-!
# Modules annihilated by a power of a sheaf of ideals

Let `I` be a sheaf of ideals on the small étale site of an algebraic space `F` and `M` an
`𝒪_F`-module.

## Main definitions

* `idealPowerMultiple`: the submodule `I ^ n · M` of `M`.
* `idealPowerQuotient`: the quotient `M / I ^ n · M`.
* `IsPowAnnihilated`: the module `M` is annihilated by `I ^ n`.
* `powAnnihilator`: the submodule of the sections annihilated by `I ^ n`.

## Main results

* `idealPowerMultiple_eq_bot_iff`: the module `M` is annihilated by `I ^ n` if and only if
  `I ^ n · M = 0`.
* `cokernel_π_app_eq_zero_iff`: a section of `M` vanishes in the quotient by a submodule if and only
  if it is a section of the submodule.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
  (𝓘 : (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).Submodule)

/-- The submodule `I ^ n · M` of `M`: the least one that contains `I(U) ^ n · M(U)` on each étale
chart `U`. -/
def idealPowerMultiple (n : ℕ) (M : Modules.{u, u} B S hS F hF) : M.Submodule :=
  sInf { N | ∀ U : SmallEtale B S hS F,
    chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
      (M.val.obj (op U))) ≤ N.toSubmodule.obj (op U) }

/-- A submodule `N` of `M` contains `I ^ n · M` if and only if it contains `I(U) ^ n · M(U)` on each
étale chart `U`. -/
theorem idealPowerMultiple_le_iff (n : ℕ) (M : Modules.{u, u} B S hS F hF) (N : M.Submodule) :
    idealPowerMultiple B S hS F hF 𝓘 n M ≤ N ↔
      ∀ U : SmallEtale B S hS F,
        chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
          (M.val.obj (op U))) ≤ N.toSubmodule.obj (op U) := by
  refine ⟨fun h U ↦ le_trans ?_ (h (op U)), fun h ↦ sInf_le h⟩
  change _ ≤ (sInf ((fun P : M.Submodule ↦ P.toSubmodule) ''
      { P : M.Submodule | ∀ V : SmallEtale B S hS F,
        chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ n • (⊤ : Submodule (chartRing B S hS F hF V)
          (M.val.obj (op V))) ≤ P.toSubmodule.obj (op V) })).obj (op U)
  rw [PresheafOfModules.Submodule.sInf_obj]
  refine le_iInf₂ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hQ U

/-- On an étale chart `U`, the submodule `I ^ n · M` contains `I(U) ^ n · M(U)`. -/
theorem le_idealPowerMultiple_obj (n : ℕ) (M : Modules.{u, u} B S hS F hF)
    (U : SmallEtale B S hS F) :
    chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
      (M.val.obj (op U))) ≤ (idealPowerMultiple B S hS F hF 𝓘 n M).toSubmodule.obj (op U) :=
  (idealPowerMultiple_le_iff B S hS F hF 𝓘 n M _).1 le_rfl U

/-- The quotient `M / I ^ n · M`. -/
abbrev idealPowerQuotient (n : ℕ) (M : Modules.{u, u} B S hS F hF) : Modules.{u, u} B S hS F hF :=
  cokernel (idealPowerMultiple B S hS F hF 𝓘 n M).ι

/-- A morphism `h : M ⟶ N` vanishes on a submodule `P` of `M` if and only if `P` is contained in the
kernel of `h`. -/
theorem submodule_ι_comp_eq_zero_iff {M N : Modules.{u, u} B S hS F hF} (P : M.Submodule)
    (h : M ⟶ N) : P.ι ≫ h = 0 ↔ P ≤ SheafOfModules.Submodule.ker h := by
  refine ⟨fun hh X x hx ↦ congrArg (fun k : P.toSheafOfModules ⟶ N ↦ k.val.app X ⟨x, hx⟩) hh,
    fun hh ↦ ?_⟩
  ext X x
  exact hh X x.property

/-- A section of `M` vanishes in the quotient by a submodule `P` if and only if it is a section of
`P`. -/
theorem cokernel_π_app_eq_zero_iff {M : Modules.{u, u} B S hS F hF} (P : M.Submodule)
    (X : (SmallEtale B S hS F)ᵒᵖ) (s : M.val.obj X) :
    (cokernel.π P.ι).val.app X s = 0 ↔ s ∈ P.obj X := by
  let T := SheafOfModules.evaluation
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) X
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T := SheafOfModules.Finite.evaluationPreservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) X
  have hh := (ShortComplex.moduleCat_exact_iff _).mp
    ((ShortComplex.exact_cokernel P.ι).map_of_mono_of_preservesKernel T inferInstance inferInstance)
  refine ⟨fun hs ↦ ?_, fun hs ↦ congrArg
    (fun k : P.toSheafOfModules ⟶ cokernel P.ι ↦ k.val.app X ⟨s, hs⟩) (cokernel.condition P.ι)⟩
  obtain ⟨t, ht⟩ := hh s hs
  exact ht ▸ t.property

/-- A module without nonzero sections on étale charts is zero. -/
theorem isZero_of_sections_eq_zero (M : Modules.{u, u} B S hS F hF)
    (h : ∀ (U : SmallEtale B S hS F) (x : M.val.obj (op U)), x = 0) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).mpr ?_
  ext ⟨U⟩ x
  simp [h U x]

/-- The restriction along a morphism `V ⟶ U` of étale charts maps `I(U) ^ k` into `I(V) ^ k`. -/
theorem chartRestrict_mem_chartIdeal_pow {U V : SmallEtale B S hS F} (g : V ⟶ U) (k : ℕ)
    {r : chartRing B S hS F hF U} (hr : r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ k) :
    chartRestrict (hF := hF) g r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ k := by
  have h : chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ≤
      (chartIdeal B S hS ⟨F, hF⟩ 𝓘 V).comap (chartRestrict (hF := hF) g) :=
    fun x hx ↦ 𝓘.map_mem g.op hx
  exact (pow_le_pow_left' h k).trans (Ideal.le_comap_pow _ k) hr

/-- The module `M` is annihilated by `I ^ k`: on each étale chart `U`, the elements of `I(U) ^ k`
annihilate `M(U)`. -/
def IsPowAnnihilated (k : ℕ) (M : Modules.{u, u} B S hS F hF) : Prop :=
  ∀ (U : SmallEtale B S hS F) (r : chartRing B S hS F hF U),
    r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ k → ∀ x : M.val.obj (op U), r • x = 0

/-- The submodule `I ^ k · M` is zero if and only if `M` is annihilated by `I ^ k`. -/
theorem idealPowerMultiple_eq_bot_iff (k : ℕ) (M : Modules.{u, u} B S hS F hF) :
    idealPowerMultiple B S hS F hF 𝓘 k M = ⊥ ↔ IsPowAnnihilated B S hS F hF 𝓘 k M := by
  rw [← le_bot_iff, idealPowerMultiple_le_iff]
  refine forall_congr' fun U ↦ ?_
  rw [show (⊥ : M.Submodule).toSubmodule.obj (op U) = ⊥ from SheafOfModules.Submodule.bot_obj M _]
  exact Submodule.smul_le.trans
    ⟨fun h r hr x ↦ h r hr x Submodule.mem_top, fun h r hr x _ ↦ h r hr x⟩

/-- The restrictions of the section `x` of `M` to étale charts `V` are annihilated by
`I(V) ^ k`. -/
def IsPowAnnihilatedSection (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    {X : (smallEtaleRingedSite B S hS F hF).Cᵒᵖ} (x : M.val.obj X) : Prop :=
  ∀ (V : SmallEtale B S hS F) (g : X ⟶ op V) (r : chartRing B S hS F hF V),
    r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ k → r • M.val.restrictₛₗ g x = 0

/-- If all restrictions of a section on `X` are annihilated by the powers `I(V) ^ k`, then the
section is annihilated by `I(X) ^ k`. -/
theorem smul_eq_zero_of_isPowAnnihilatedSection (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    {X : (smallEtaleRingedSite B S hS F hF).Cᵒᵖ} {x : M.val.obj X}
    (hx : IsPowAnnihilatedSection B S hS F hF 𝓘 k M x) (r : chartRing B S hS F hF X.unop)
    (hr : r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 X.unop ^ k) : r • x = 0 := by
  have h := hx X.unop (𝟙 X) r hr
  rwa [show M.val.restrictₛₗ (𝟙 X) x = x from
    congrArg (fun f ↦ f x) (M.val.presheaf.map_id X)] at h

/-- The submodule of the sections of `M` all of whose restrictions are annihilated by `I ^ k`. -/
def powAnnihilator (k : ℕ) (M : Modules.{u, u} B S hS F hF) : M.Submodule where
  toSubmodule :=
    { obj X :=
        { carrier := {x : M.val.obj X | IsPowAnnihilatedSection B S hS F hF 𝓘 k M x}
          add_mem' ha hb V g r hr := by
            rw [map_add, smul_add, ha V g r hr, hb V g r hr, add_zero]
          zero_mem' V g r hr := by rw [map_zero, smul_zero]
          smul_mem' c a ha V g r hr := by
            rw [map_smulₛₗ, smul_smul, mul_comm, ← smul_smul, ha V g r hr, smul_zero] }
      map f x hx V g r hr := by
        rw [← show _ = M.val.restrictₛₗ g (M.val.restrictₛₗ f x) from M.val.map_comp_apply f g x]
        exact hx V (f ≫ g) r hr }
  isSheaf {X} s hs V g r hr := by
    refine M.isSheaf.isSeparated V _ (GrothendieckTopology.pullback_stable _ g.unop hs) _ 0
      fun W i hi ↦ ?_
    change M.val.restrictₛₗ i.op (r • M.val.restrictₛₗ g s) = M.val.restrictₛₗ i.op 0
    rw [map_zero, map_smulₛₗ,
      ← show _ = M.val.restrictₛₗ i.op (M.val.restrictₛₗ g s) from M.val.map_comp_apply g i.op s]
    exact smul_eq_zero_of_isPowAnnihilatedSection B S hS F hF 𝓘 k M hi _
      (chartRestrict_mem_chartIdeal_pow B S hS F hF 𝓘 i k hr)

/-- If all sections of `M` are sections of `powAnnihilator`, then `M` is annihilated by `I ^ k`. -/
theorem isPowAnnihilated_of_mem_powAnnihilator (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    (h : ∀ (U : SmallEtale B S hS F) (x : M.val.obj (op U)),
      x ∈ (powAnnihilator B S hS F hF 𝓘 k M).obj (op U)) :
    IsPowAnnihilated B S hS F hF 𝓘 k M := fun U r hr x ↦
  smul_eq_zero_of_isPowAnnihilatedSection B S hS F hF 𝓘 k M (h U x) r hr

/-- The quotient `M / I ^ k · M` is annihilated by `I ^ k`. -/
theorem isPowAnnihilated_idealPowerQuotient (k : ℕ) (M : Modules.{u, u} B S hS F hF) :
    IsPowAnnihilated B S hS F hF 𝓘 k (idealPowerQuotient B S hS F hF 𝓘 k M) := by
  let π := cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι
  let P := powAnnihilator B S hS F hF 𝓘 k (idealPowerQuotient B S hS F hF 𝓘 k M)
  have hπ : π ≫ cokernel.π P.ι = 0 := by
    ext X y
    refine (cokernel_π_app_eq_zero_iff B S hS F hF P X (π.val.app X y)).mpr fun V g r hr ↦ ?_
    have h : r • (idealPowerQuotient B S hS F hF 𝓘 k M).val.restrictₛₗ g (π.val.app X y) =
        π.val.app (op V) (r • M.val.restrictₛₗ g y) :=
      (congrArg (r • ·) (PresheafOfModules.naturality_apply π.val g y).symm).trans
        ((π.val.app (op V)).hom.map_smul r _).symm
    rw [h]
    exact (cokernel_π_app_eq_zero_iff B S hS F hF _ (op V) _).mpr
      (le_idealPowerMultiple_obj B S hS F hF 𝓘 k M V
        (Submodule.smul_mem_smul hr Submodule.mem_top))
  have h0 : cokernel.π P.ι = 0 := (cancel_epi π).mp (by rw [hπ, comp_zero])
  refine isPowAnnihilated_of_mem_powAnnihilator B S hS F hF 𝓘 k _ fun U x ↦ ?_
  refine (cokernel_π_app_eq_zero_iff B S hS F hF P (op U) x).mp ?_
  exact congrArg (fun q : _ ⟶ cokernel P.ι ↦ q.val.app (op U) x) h0

/-- The submodule `I ^ k · (M / I ^ k · M)` is zero. -/
theorem idealPowerMultiple_idealPowerQuotient_eq_bot (k : ℕ) (M : Modules.{u, u} B S hS F hF) :
    idealPowerMultiple B S hS F hF 𝓘 k (idealPowerQuotient B S hS F hF 𝓘 k M) = ⊥ :=
  (idealPowerMultiple_eq_bot_iff B S hS F hF 𝓘 k _).mpr
    (isPowAnnihilated_idealPowerQuotient B S hS F hF 𝓘 k M)

end AlgebraicGeometry.Space
