/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAdicSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent adic systems on an algebraic space

Let `F` be an algebraic space over a scheme `S` and let `𝓘 ⊆ 𝒪_F` be a sheaf of ideals on its
small étale ringed site. This file defines the category `Coh(F, 𝓘)` of inverse systems `(E_n)` of
coherent `𝒪_F`-modules such that `E_n` is annihilated by `𝓘 ^ n` and
`E_{n + 1} / 𝓘 ^ n E_{n + 1} = E_n`, together with the subsheaf `𝓘 ^ n M` and the quotient
`M / 𝓘 ^ n M` it is built from, and shows that a map in it is surjective exactly when it is
surjective at the lowest level.

The subsheaf `𝓘 ^ n M` is the least sheaf submodule of `M` which, over every étale chart `U`,
contains `𝓘(U) ^ n • M(U)`. The inverse systems are indexed by `ℕᵒᵖ` from zero, so the term at `n`
is `E_{n + 1}` in the numbering by positive integers.

## Main definitions

* `AlgebraicGeometry.Space.idealPowerMultiple` — the subsheaf `𝓘 ^ n M`.
* `AlgebraicGeometry.Space.idealPowerQuotient` — the quotient `M / 𝓘 ^ n M`.
* `AlgebraicGeometry.Space.IsPowAnnihilated` and
  `AlgebraicGeometry.Space.IsPowAnnihilatedSection` — annihilation of the sections of a module,
  respectively of one section and all of its restrictions, by `𝓘 ^ k`.
* `AlgebraicGeometry.Space.powAnnihilator` — the sheaf submodule of the sections annihilated by
  `𝓘 ^ k` after every restriction.

## Main results

* `AlgebraicGeometry.Space.idealPowerMultiple_le_iff` — the chartwise universal property
  characterizing `𝓘 ^ n M`.
* `AlgebraicGeometry.Space.le_idealPowerMultiple_obj` — `𝓘 ^ n M` contains `𝓘(U) ^ n • M(U)`
  over every chart `U`.
* `AlgebraicGeometry.Space.idealPowerMultiple_eq_bot_iff` — `𝓘 ^ k M` vanishes exactly when
  `𝓘 ^ k` annihilates the sections of `M` over every chart.
* `AlgebraicGeometry.Space.cokernel_π_app_eq_zero_iff` — a section dies in the quotient by a
  sheaf submodule exactly when it is a section of that submodule.

## References

* [Stacks Project, Tag 08B3](https://stacks.math.columbia.edu/tag/08B3)
* [Stacks Project, Tag 089P](https://stacks.math.columbia.edu/tag/089P)
* [Stacks Project, Tag 08BB](https://stacks.math.columbia.edu/tag/08BB)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (𝓘 : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule)

/-! ### The subsheaf `𝓘 ^ n M` and its quotient -/

/-- The subsheaf `𝓘 ^ n M` of a module `M` on an algebraic space, for a sheaf of ideals
`𝓘 ⊆ 𝒪_F` on its small étale site.

It is the least sheaf submodule of `M` containing, over every étale chart `U`, the submodule
`𝓘(U) ^ n • M(U)`. -/
def idealPowerMultiple (n : ℕ) (M : Modules.{u, u} B S hS F hF) : M.Submodule :=
  sInf { N | ∀ U : SmallEtale B S hS F,
    chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
      (M.val.obj (op U))) ≤ N.toSubmodule.obj (op U) }

/-- The chartwise universal property characterizing the subsheaf `𝓘 ^ n M`: it is contained in
a sheaf submodule `N` exactly when `N` contains `𝓘(U) ^ n • M(U)` over every étale chart. -/
theorem idealPowerMultiple_le_iff (n : ℕ) (M : Modules.{u, u} B S hS F hF) (N : M.Submodule) :
    idealPowerMultiple B S hS F hF 𝓘 n M ≤ N ↔
      ∀ U : SmallEtale B S hS F,
        chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
          (M.val.obj (op U))) ≤ N.toSubmodule.obj (op U) := by
  refine ⟨fun h U => le_trans ?_ (h (op U)), fun h => sInf_le h⟩
  change _ ≤ (sInf ((fun P : M.Submodule => P.toSubmodule) ''
      { P : M.Submodule | ∀ V : SmallEtale B S hS F,
        chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ n • (⊤ : Submodule (chartRing B S hS F hF V)
          (M.val.obj (op V))) ≤ P.toSubmodule.obj (op V) })).obj (op U)
  rw [PresheafOfModules.Submodule.sInf_obj]
  refine le_iInf₂ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hQ U

/-- Over every étale chart, the subsheaf `𝓘 ^ n M` contains `𝓘(U) ^ n • M(U)`. -/
theorem le_idealPowerMultiple_obj (n : ℕ) (M : Modules.{u, u} B S hS F hF)
    (U : SmallEtale B S hS F) :
    chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ n • (⊤ : Submodule (chartRing B S hS F hF U)
      (M.val.obj (op U))) ≤ (idealPowerMultiple B S hS F hF 𝓘 n M).toSubmodule.obj (op U) :=
  (idealPowerMultiple_le_iff B S hS F hF 𝓘 n M _).1 le_rfl U

/-- The quotient `M / 𝓘 ^ n M` of a module on an algebraic space. -/
abbrev idealPowerQuotient (n : ℕ) (M : Modules.{u, u} B S hS F hF) :
    Modules.{u, u} B S hS F hF :=
  cokernel (idealPowerMultiple B S hS F hF 𝓘 n M).ι

/-! ### Sections of a sheaf submodule and of a sheaf quotient -/

/-- A section of the zero sheaf submodule vanishes. -/
theorem eq_zero_of_mem_bot_submodule (M : Modules.{u, u} B S hS F hF)
    (X : (SmallEtale B S hS F)ᵒᵖ) {x : M.val.obj X}
    (hx : x ∈ (⊥ : M.Submodule).obj X) : x = 0 :=
  (SheafOfModules.Submodule.mem_ker (𝟙 M) X x).mp
    ((bot_le (a := SheafOfModules.Submodule.ker (𝟙 M))) X hx)

/-- The inclusion of a sheaf submodule `P` of `M` is annihilated by `h : M ⟶ N` exactly when
`P` is contained in the kernel of `h`. -/
theorem submodule_ι_comp_eq_zero_iff {M N : Modules.{u, u} B S hS F hF}
    (P : M.Submodule) (h : M ⟶ N) :
    P.ι ≫ h = 0 ↔ P ≤ SheafOfModules.Submodule.ker h := by
  refine ⟨fun hh X x hx => congrArg (fun k : P.toSheafOfModules ⟶ N => k.val.app X ⟨x, hx⟩) hh,
    fun hh => ?_⟩
  ext X x
  exact hh X x.property

/-- A section of a module on an algebraic space dies in the quotient by a sheaf submodule
exactly when it is a section of that submodule. -/
theorem cokernel_π_app_eq_zero_iff {M : Modules.{u, u} B S hS F hF} (P : M.Submodule)
    (X : (SmallEtale B S hS F)ᵒᵖ) (s : M.val.obj X) :
    (cokernel.π P.ι).val.app X s = 0 ↔ s ∈ P.obj X := by
  let T := SheafOfModules.evaluation
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) X
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) X
  have hh := (ShortComplex.moduleCat_exact_iff _).mp
    ((ShortComplex.exact_cokernel P.ι).map_of_mono_of_preservesKernel T inferInstance inferInstance)
  refine ⟨fun hs => ?_, fun hs => congrArg
    (fun k : P.toSheafOfModules ⟶ cokernel P.ι => k.val.app X ⟨s, hs⟩) (cokernel.condition P.ι)⟩
  obtain ⟨t, ht⟩ := hh s hs
  exact ht ▸ t.property

/-- A module on an algebraic space with no nonzero section over any étale chart is a zero
object. -/
theorem isZero_of_sections_eq_zero (M : Modules.{u, u} B S hS F hF)
    (h : ∀ (U : SmallEtale B S hS F) (x : M.val.obj (op U)), x = 0) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).mpr ?_
  ext X x
  obtain ⟨U⟩ := X
  simp [h U x]

/-! ### Annihilation by a power of `𝓘` -/

/-- Restriction of a section along the identity leaves it unchanged. -/
theorem restrictₛₗ_id (M : Modules.{u, u} B S hS F hF)
    {X : ((smallEtaleRingedSite B S hS F hF).C)ᵒᵖ} (x : M.val.obj X) :
    M.val.restrictₛₗ (𝟙 X) x = x := by
  change M.val.presheaf.map (𝟙 X) x = x
  rw [M.val.presheaf.map_id X]
  rfl

/-- Restriction of sections is functorial. -/
theorem restrictₛₗ_restrictₛₗ (M : Modules.{u, u} B S hS F hF)
    {X Y Z : ((smallEtaleRingedSite B S hS F hF).C)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : M.val.obj X) :
    M.val.restrictₛₗ g (M.val.restrictₛₗ f x) = M.val.restrictₛₗ (f ≫ g) x :=
  (PresheafOfModules.map_comp_apply M.val f g x).symm

/-- Restriction along a morphism of étale charts carries the `k`-th power of the ideal of
sections of `𝓘` into the `k`-th power of the ideal of sections over the smaller chart. -/
theorem chartRestrict_mem_chartIdeal_pow {U V : SmallEtale B S hS F} (g : V ⟶ U) (k : ℕ)
    {r : chartRing B S hS F hF U} (hr : r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ k) :
    chartRestrict (hF := hF) g r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ k := by
  have h : chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ≤
      (chartIdeal B S hS ⟨F, hF⟩ 𝓘 V).comap (chartRestrict (hF := hF) g) :=
    fun x hx => 𝓘.map_mem g.op hx
  exact ((pow_le_pow_left' h k).trans (Ideal.le_comap_pow _ k)) hr

/-- `𝓘 ^ k` annihilates the sections of `M`: over every étale chart `U`, every section of
`𝓘 ^ k` over `U` kills every section of `M` over `U`. -/
def IsPowAnnihilated (k : ℕ) (M : Modules.{u, u} B S hS F hF) : Prop :=
  ∀ (U : SmallEtale B S hS F) (r : chartRing B S hS F hF U),
    r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 U ^ k → ∀ x : M.val.obj (op U), r • x = 0

/-- The subsheaf `𝓘 ^ k M` vanishes exactly when `𝓘 ^ k` annihilates the sections of `M` over
every étale chart. -/
theorem idealPowerMultiple_eq_bot_iff (k : ℕ) (M : Modules.{u, u} B S hS F hF) :
    idealPowerMultiple B S hS F hF 𝓘 k M = ⊥ ↔ IsPowAnnihilated B S hS F hF 𝓘 k M := by
  refine ⟨fun h U r hr x => eq_zero_of_mem_bot_submodule B S hS F hF M (op U)
    ((idealPowerMultiple_le_iff B S hS F hF 𝓘 k M ⊥).mp h.le U
      (Submodule.smul_mem_smul hr Submodule.mem_top)), fun h => ?_⟩
  refine le_antisymm ((idealPowerMultiple_le_iff B S hS F hF 𝓘 k M ⊥).mpr fun U => ?_) bot_le
  refine Submodule.smul_le.mpr fun r hr x _ => ?_
  rw [h U r hr x]
  exact Submodule.zero_mem _

/-- A section of `M` whose restriction to any further étale chart `V` is annihilated by
`𝓘(V) ^ k`. -/
def IsPowAnnihilatedSection (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    {X : ((smallEtaleRingedSite B S hS F hF).C)ᵒᵖ} (x : M.val.obj X) : Prop :=
  ∀ (V : SmallEtale B S hS F) (g : X ⟶ op V) (r : chartRing B S hS F hF V),
    r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 V ^ k → r • M.val.restrictₛₗ g x = 0

/-- A section annihilated by `𝓘 ^ k` after every restriction is annihilated by `𝓘 ^ k`. -/
theorem smul_eq_zero_of_isPowAnnihilatedSection (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    {X : ((smallEtaleRingedSite B S hS F hF).C)ᵒᵖ} {x : M.val.obj X}
    (hx : IsPowAnnihilatedSection B S hS F hF 𝓘 k M x)
    (r : chartRing B S hS F hF X.unop)
    (hr : r ∈ chartIdeal B S hS ⟨F, hF⟩ 𝓘 X.unop ^ k) : r • x = 0 := by
  have h := hx X.unop (𝟙 X) r hr
  rwa [restrictₛₗ_id] at h

/-- The sheaf submodule of the sections annihilated by `𝓘 ^ k` after every restriction. -/
def powAnnihilator (k : ℕ) (M : Modules.{u, u} B S hS F hF) : M.Submodule where
  toSubmodule :=
    { obj X :=
        { carrier := {x : M.val.obj X | IsPowAnnihilatedSection B S hS F hF 𝓘 k M x}
          add_mem' := by
            intro a b ha hb V g r hr
            rw [map_add, smul_add, ha V g r hr, hb V g r hr, add_zero]
          zero_mem' := by
            intro V g r hr
            rw [map_zero, smul_zero]
          smul_mem' := by
            intro c a ha V g r hr
            rw [map_smulₛₗ, smul_smul, mul_comm, ← smul_smul, ha V g r hr, smul_zero] }
      map := by
        intro X Y f x hx V g r hr
        rw [restrictₛₗ_restrictₛₗ B S hS F hF M f g x]
        exact hx V (f ≫ g) r hr }
  isSheaf := by
    intro X s hs V g r hr
    refine M.isSheaf.isSeparated V _ (GrothendieckTopology.pullback_stable _ g.unop hs) _ 0
      fun W i hi => ?_
    change M.val.restrictₛₗ i.op (r • M.val.restrictₛₗ g s) = M.val.restrictₛₗ i.op 0
    rw [map_zero, map_smulₛₗ, restrictₛₗ_restrictₛₗ B S hS F hF M g i.op s]
    exact smul_eq_zero_of_isPowAnnihilatedSection B S hS F hF 𝓘 k M hi
      (chartRestrict (hF := hF) i r)
      (chartRestrict_mem_chartIdeal_pow B S hS F hF 𝓘 i k hr)

/-- A module all of whose sections lie in `powAnnihilator 𝓘 k` is annihilated by `𝓘 ^ k`. -/
theorem isPowAnnihilated_of_mem_powAnnihilator (k : ℕ) (M : Modules.{u, u} B S hS F hF)
    (h : ∀ (U : SmallEtale B S hS F) (x : M.val.obj (op U)),
      x ∈ (powAnnihilator B S hS F hF 𝓘 k M).obj (op U)) :
    IsPowAnnihilated B S hS F hF 𝓘 k M := fun U r hr x =>
  smul_eq_zero_of_isPowAnnihilatedSection B S hS F hF 𝓘 k M (h U x) r hr

end AlgebraicGeometry.Space

end
