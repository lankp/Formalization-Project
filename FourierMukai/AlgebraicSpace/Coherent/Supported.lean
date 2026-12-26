/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.DbCoh
public import FourierMukai.ForMathlib.Algebra.Homology.SerreClass
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentArtinRees
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentCompletionFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
public import StacksFrontier.AlgebraicGeometry.Spaces.FittingGeneratorOpenSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealPowerModuleCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealPowerSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion

/-!
# Coherent modules supported on a closed subspace

Let `X` be an algebraic space and `T ⊆ |X|`.  The coherent `𝒪_X`-modules supported on `T` are a
Serre class in `Coh(X)`.  If `X` is Noetherian and `T` is the point set of a closed subspace with
ideal sheaf `I`, a coherent module is supported on `T` exactly when a power of `I` annihilates it,
and every coherent module `M` has, for each coherent submodule `K` supported on `T`, a coherent
submodule `Iⁿ M` with `Iⁿ M ∩ K = 0` and `M / Iⁿ M` supported on `T`.

## Main definitions

* `FourierMukai.AlgebraicSpace.cohSupported`: the coherent modules supported on `T`.

## Main results

* `FourierMukai.AlgebraicSpace.cohSupported_iff_exists_idealPowSubmodule_eq_bot`: a coherent module
  is supported on a closed subspace exactly when a power of the ideal sheaf annihilates it.
* `FourierMukai.AlgebraicSpace.exists_mono_cokernel_cohSupported`: the consequence of the Artin-Rees
  lemma stated above.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UK, 07UL.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- The coherent `𝒪_X`-modules supported on `T ⊆ |X|`, as a property of the objects of `Coh(X)`. -/
def cohSupported (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    ObjectProperty (CoherentModules.{u, u} B S hS X.1 X.2) :=
  (supportedModules B S hS X T).inverseImage (isCoherent.{u, u} B S hS X.1 X.2).ι

/-- The coherent modules supported on `T` are a Serre class in `Coh(X)`. -/
instance isSerreClass_cohSupported (T : Set (Pts X)) : (cohSupported X T).IsSerreClass := by
  have := supportedModules_isSerreClass B S hS X T
  unfold cohSupported
  infer_instance

/-- A section lies in the zero submodule exactly when it is zero. -/
theorem mem_bot_obj_iff {M : Space.Modules.{u, u} B S hS X.1 X.2} {U : (SmallEtale B S hS X.1)ᵒᵖ}
    {s : M.val.obj U} : s ∈ (⊥ : M.Submodule).obj U ↔ s = 0 :=
  (iff_of_eq (congrArg (s ∈ ·) (Stacks.IdealTorsion.Eta.bot_submodule_obj M U))).trans
    (Submodule.mem_bot _)

/-- On a Noetherian algebraic space, a coherent module is supported on a closed subspace `Z`
exactly when a power of the ideal sheaf of `Z` annihilates it.  This is AxiomMath's Stacks 07UK. -/
theorem cohSupported_iff_exists_idealPowSubmodule_eq_bot (hX : IsNoetherianSpace X)
    (Z : ClosedSubspaces B S hS X.1) (M : CoherentModules.{u, u} B S hS X.1 X.2) :
    cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) M ↔
      ∃ n, idealPowSubmodule (definingIdeals B S hS X Z) n M.obj = ⊥ := by
  rw [range_pointsMap_ι_eq_idealZeroLocus]
  exact (exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus B S hS
    B.contains_terminal X hX M.obj
    M.property _ (isQuasicoherentOnSite_definingIdeals B S hS X Z)).symm

open Stacks.SheafOfModules.ImageSubsheaf in
/-- Let `Z` be a closed subspace of a Noetherian algebraic space, with ideal sheaf `I`, and let `K`
be a coherent submodule supported on `Z` of a coherent module `M`.  Then `Iⁿ M ∩ K = 0` for some
`n`: by the Artin-Rees lemma (AxiomMath's Stacks 07UL), `I^{d + c} M ∩ K ⊆ I^d K` for some `c` and
all `d`, and `I^d K = 0` for some `d` (Stacks 07UK). -/
theorem exists_idealPowSubmodule_inf_eq_bot (hX : IsNoetherianSpace X)
    (Z : ClosedSubspaces B S hS X.1) {K M : CoherentModules.{u, u} B S hS X.1 X.2} (k : K ⟶ M)
    [Mono k.hom] (hK : cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) K) :
    ∃ n, idealPowerMultiple B S hS X.1 X.2 (definingIdeals B S hS X Z) n M.obj ⊓
      monoRangeSubmodule k.hom = ⊥ := by
  set I := definingIdeals B S hS X Z
  obtain ⟨d, hd⟩ := (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z K).1 hK
  obtain ⟨c, hc⟩ := exists_idealPowSmul_inf_eq B S hS X.1 X.2 B.contains_terminal hX M.obj
    M.property
    (monoRangeSubmodule k.hom)
    (SheafOfModules.IsQuasicoherentOnSite.of_iso (monoRangeSubmoduleIso k.hom)
      K.property.toIsQuasicoherentOnSite) I (isQuasicoherentOnSite_definingIdeals B S hS X Z)
  refine ⟨d + c, ?_⟩
  rw [idealPowerMultiple_eq_idealPowSubmodule, ← hc (d + c) (by lia), Nat.add_sub_cancel,
    ← le_bot_iff]
  refine (Stacks.Sites.idealPowSmul_mono_right I d inf_le_right).trans
    (Stacks.Sites.idealPowSmul_le I d fun U a ha z hz ↦ ?_)
  obtain ⟨x, rfl⟩ := hz
  have hx := smul_mem_idealPowSubmodule I ha x
  rw [hd] at hx
  have h := congrArg (k.hom.val.app U).hom (mem_bot_obj_iff.1 hx)
  rw [map_zero] at h
  exact mem_bot_obj_iff.2 (((k.hom.val.app U).hom.map_smul a x).symm.trans h)

open Stacks.SheafOfModules.ImageSubsheaf in
/-- Let `Z` be a closed subspace of a Noetherian algebraic space and `K` a coherent submodule
supported on `Z` of a coherent module `M`.  Then `M` has a coherent submodule `N` that meets `K` in
zero, with `M / N` supported on `Z`.  This is the hypothesis of
`CochainComplex.exists_quasiIso_forall_prop_X` for the coherent modules supported on `Z`. -/
theorem exists_mono_cokernel_cohSupported (hX : IsNoetherianSpace X)
    [Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)]
    (Z : ClosedSubspaces B S hS X.1) ⦃K M : CoherentModules.{u, u} B S hS X.1 X.2⦄ (k : K ⟶ M)
    [Mono k] (hK : cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) K) :
    ∃ (N : CoherentModules.{u, u} B S hS X.1 X.2) (n : N ⟶ M), Mono n ∧
      cohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) (cokernel n) ∧
        ∀ ⦃T : CoherentModules.{u, u} B S hS X.1 X.2⦄ (a : T ⟶ N) (b : T ⟶ K),
          a ≫ n = b ≫ k → a = 0 := by
  have : Mono k.hom := Functor.map_mono (isCoherent.{u, u} B S hS X.1 X.2).ι k
  obtain ⟨m, hm⟩ := exists_idealPowSubmodule_inf_eq_bot hX Z k hK
  set I := definingIdeals B S hS X Z
  have hI := isQuasicoherentOnSite_definingIdeals B S hS X Z
  let N : CoherentModules.{u, u} B S hS X.1 X.2 :=
    ⟨(idealPowerMultiple B S hS X.1 X.2 I m M.obj).toSheafOfModules,
      isCoherent_idealPowerMultiple B S hS X.1 X.2 I hI M.obj M.property m⟩
  let n : N ⟶ M := ObjectProperty.homMk (idealPowerMultiple B S hS X.1 X.2 I m M.obj).ι
  have hn : Mono n := (isCoherent.{u, u} B S hS X.1 X.2).ι.mono_of_mono_map
    (inferInstanceAs (Mono (idealPowerMultiple B S hS X.1 X.2 I m M.obj).ι))
  refine ⟨N, n, hn, ?_, fun T a b h ↦ ?_⟩
  · let Q : CoherentModules.{u, u} B S hS X.1 X.2 := ⟨idealPowerQuotient B S hS X.1 X.2 I m M.obj,
      isCoherent_idealPowerQuotient B S hS X.1 X.2 I hI M.obj M.property m⟩
    have hQ := (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z Q).2 ⟨m, by
      rw [← idealPowerMultiple_eq_idealPowSubmodule]
      exact idealPowerMultiple_idealPowerQuotient_eq_bot B S hS X.1 X.2 I m M.obj⟩
    exact ObjectProperty.prop_of_iso _ ((isCoherent.{u, u} B S hS X.1 X.2).isoMk
      (PreservesCokernel.iso (isCoherent.{u, u} B S hS X.1 X.2).ι n).symm) hQ
  · refine ObjectProperty.hom_ext _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_))
    ext x
    have hx : n.hom.val.app U (a.hom.val.app U x) = k.hom.val.app U (b.hom.val.app U x) :=
      congr($(h).hom.val.app U x)
    have h0 : n.hom.val.app U (a.hom.val.app U x) ∈ (⊥ : M.obj.Submodule).obj U := by
      rw [← hm]
      exact ⟨(a.hom.val.app U x).2, ⟨_, hx.symm⟩⟩
    exact Subtype.ext (mem_bot_obj_iff.1 h0)

end FourierMukai.AlgebraicSpace
