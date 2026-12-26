/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.RingTheory.FiniteType
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.QuasicoherentIso
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.SectionModuleFinite
public import StacksFrontier.AlgebraicGeometry.BlowUpSeparatedInput.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RelativeProjQuasiCompact
public import StacksFrontier.AlgebraicGeometry.ProjLargeDegreeSections.Noetherian
public import StacksFrontier.AlgebraicGeometry.RelativeProj.FiniteTypeConditions
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.DegreeOneGeneration
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleSheafShiftedSum

/-!
# The pieces of large degree of a graded module are direct images from the relative Proj

Let $\mathcal{A}$ be a quasi-coherent graded algebra on a Noetherian scheme $X$, generated in degree
one, with $\mathcal{A}_0$ finite over $\mathcal{O}_X$ and $\mathcal{A}$ of finite type over
$\mathcal{A}_0$, let $\pi \colon P \to X$ be its relative Proj and let $\mathcal{M}$ be a graded
$\mathcal{A}$-module of finite type with quasi-coherent pieces.  The canonical morphism
$\mathcal{M}_m \to \pi_*(\mathcal{M}(m))^{\sim}$ is an isomorphism for $m \gg 0$, as used in the
proof of [Lan26l, Theorem 5.5] (`thm:global_growth`).

## Main definitions

* `Stacks.RelativeProj.Situation.degreePushforwardHom`: the morphism $\mathcal{M}_m \to
  \pi_*(\mathcal{M}(m))^{\sim}$.

## Main results

* `Stacks.RelativeProj.Situation.bijective_degreePushforwardHom_app_iff`: on the sections over an
  affine open subset $W$ it is the map $M_m \to \Gamma(\operatorname{Proj}(A), M(m)^{\sim})$ for
  $A = \Gamma(W, \mathcal{A})$ and $M = \Gamma(W, \mathcal{M})$.
* `Stacks.RelativeProj.Situation.exists_forall_isIso_degreePushforwardHom`: it is an isomorphism
  for $m \gg 0$.

## References

* [Lan26l], the proof of Theorem 5.5 (`thm:global_growth`)
* [Stacks, Tags 01O7, 0AG7]

## Tags

relative Proj, graded module, direct image
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjLargeDegreeSections
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality
open Stacks.AlgebraicGeometry.ProjShiftedSections Stacks.GradedModule

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] Stacks.RelativeProj.Situation.sectionModuleDecomposition

noncomputable section

namespace Stacks.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-! ### The sections of a shift -/

/-- The identification $\Gamma(U, \mathcal{M}(n)) = \Gamma(U, \mathcal{M})(n)$ carries the component
of degree $k$ to the component of degree $k + n$. -/
theorem sectionModuleShiftAddHom_apply_add (U : s.base.Opens) (n k : ℤ)
    (z : sectionModule (ℳ.shift n) U) :
    (sectionModuleShiftAddHom ℳ U n z : DirectSum ℤ (sectionModulePieces ℳ U)) (k + n) =
      (z : DirectSum ℤ (sectionModulePieces (ℳ.shift n) U)) k := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; rfl
  | of i x =>
    rw [sectionModuleShiftAddHom_of]
    obtain rfl | hik := eq_or_ne i k
    · exact (DirectSum.of_eq_same _ _).trans (DirectSum.of_eq_same _ _).symm
    · exact (DirectSum.of_eq_of_ne _ _ _ (by lia)).trans
        (DirectSum.of_eq_of_ne (β := sectionModulePieces (ℳ.shift n) U) _ _ x hik.symm).symm
  | add z z' hz hz' => rw [map_add]; exact congrArg₂ (· + ·) hz hz'

/-- The identification $\Gamma(U, \mathcal{M}(n)) = \Gamma(U, \mathcal{M})(n)$ is bijective. -/
theorem bijective_sectionModuleShiftAddHom (U : s.base.Opens) (n : ℤ) :
    Function.Bijective (sectionModuleShiftAddHom ℳ U n) := by
  refine ⟨fun z z' h ↦ DFinsupp.ext fun k ↦ ?_, fun y ↦ ?_⟩
  · rw [← sectionModuleShiftAddHom_apply_add ℳ U n k z, h, sectionModuleShiftAddHom_apply_add]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of j x =>
      obtain ⟨k, rfl⟩ : ∃ k, j = k + n := ⟨j - n, by lia⟩
      exact ⟨_, sectionModuleShiftAddHom_of ℳ U n k x⟩
    | add y y' hy hy' =>
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hy'
      exact ⟨z + z', map_add _ _ _⟩

/-- The comparison $\Gamma(W, \mathcal{M}(n))^{\sim} \to \Gamma(W, \mathcal{M})(n)^{\sim}$ on the
chart over an affine open subset $W$ is an isomorphism. -/
theorem isIso_moduleChartShiftComparison (W : s.base.affineOpens) (n : ℤ) :
    IsIso (moduleChartShiftComparison ℳ W n) := by
  let φ := sectionModuleShiftLinearMap ℳ W.1 n
  let e := LinearEquiv.ofBijective φ (bijective_sectionModuleShiftAddHom ℳ W.1 n)
  have he (z) : e.symm (φ z) = z := e.symm_apply_apply z
  have he' (z) : φ (e.symm z) = z := e.apply_symm_apply z
  have hψ (k : ℤ) (y : sectionModule ℳ W.1)
      (hy : y ∈ shiftedGrading (sectionModuleGrading ℳ W.1) n k) :
      (e.symm : _ →ₗ[s.sectionRing W.1] _) y ∈ sectionModuleGrading (ℳ.shift n) W.1 k := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, ((congrArg e.symm (sectionModuleShiftAddHom_of ℳ W.1 n k x)).symm.trans
      (he (DirectSum.of (sectionModulePieces (ℳ.shift n) W.1) k x))).symm⟩
  refine ⟨associatedModuleSheafMap
    (s.sectionRingGrading W.1) (shiftedGrading (sectionModuleGrading ℳ W.1) n)
    (sectionModuleGrading (ℳ.shift n) W.1) (e.symm : _ →ₗ[s.sectionRing W.1] _) hψ, ?_, ?_⟩
  · refine (associatedModuleSheafMap_comp
      _ _ _ _ _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ (associatedModuleSheafMap_id _ _)
    congr 1
    exact LinearMap.ext he
  · refine (associatedModuleSheafMap_comp
      _ _ _ _ _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ (associatedModuleSheafMap_id _ _)
    congr 1
    exact LinearMap.ext he'

/-! ### The canonical morphism -/

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- The canonical morphism $\mathcal{M}_m \to \pi_*(\mathcal{M}(m))^{\sim}$, for a graded module
$\mathcal{M}$ with quasi-coherent pieces and the projection $\pi$ of the relative Proj: the
transpose of the component $\pi^*\mathcal{M}_m \to (\mathcal{M}(m))^{\sim}$ of degree $m$ of the
canonical map of [Stacks, Tag 01O7] (7), `Stacks.RelativeProj.Situation.shiftedDegreeSheafMap`. -/
def degreePushforwardHom (m : ℤ) :
    ℳ.piece m ⟶ (Scheme.Modules.pushforward (relativeProjToBase s)).obj
      (moduleSheaf (ℳ.shift m)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _
    (shiftedDegreeSheafMap ℳ m)

/-- Bijectivity along the sides of a commutative square of maps. -/
private theorem bijective_iff_of_square {A B C D E F : Type*} {f : A → B} {t : B → C}
    {c : C → D} {o : A → E} {g : E → F} {r : F → D} (ht : Function.Bijective t)
    (hc : Function.Bijective c) (ho : Function.Bijective o) (hr : Function.Bijective r)
    (h : ∀ m, c (t (f m)) = r (g (o m))) : Function.Bijective f ↔ Function.Bijective g := by
  have key : (c ∘ t) ∘ f = (r ∘ g) ∘ o := funext h
  rw [← (hc.comp ht).of_comp_iff' f, key, ho.of_comp_iff, hr.of_comp_iff']

/-- The morphism $\mathcal{M}_n \to \pi_*(\mathcal{M}(n))^{\sim}$ is bijective on the sections over
an affine open subset $W$ if and only if the map $M_n \to \Gamma(\operatorname{Proj}(A),
M(n)^{\sim})$ is bijective, for $A = \Gamma(W, \mathcal{A})$ and $M = \Gamma(W, \mathcal{M})$
(`Stacks.RelativeProj.Situation.shiftedDegreeSheafMap_chart`). -/
theorem bijective_degreePushforwardHom_app_iff (W : s.base.affineOpens) (n : ℤ) :
    Function.Bijective ((degreePushforwardHom ℳ n).val.app (op W.1)).hom ↔
      Function.Bijective
        (degreeNToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1) n) := by
  let of (m : (ℳ.piece n).val.obj (op W.1)) : sectionModuleGrading ℳ W.1 n :=
    ⟨DirectSum.of (sectionModulePieces ℳ W.1) n m, mem_sectionModuleGrading_of ℳ W.1 m⟩
  have hof : Function.Bijective of :=
    ⟨fun a b h ↦ DirectSum.of_injective n (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦
      ⟨x, Subtype.ext hx⟩⟩
  have := isIso_moduleChartShiftComparison ℳ W n
  let V := relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)
  have hV : ⊤ ≤ V := fun x _ ↦
    (opensRange_relativeProjChart s W).le ⟨x, rfl⟩
  have hi : IsIso (homOfLE (le_top : V ≤ ⊤)) :=
    ⟨homOfLE hV, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine bijective_iff_of_square
    ((modulesDirectedGlueData (ℳ.shift n)).chartSectionsIso W
      (preimage_le_opensRange_relativeProjChart W)).toLinearEquiv.bijective ?_ hof ?_
    (shiftedDegreeSheafMap_chart ℳ W n)
  · exact (((_root_.SheafOfModules.evaluation _ (op V)).mapIso
      (@asIso _ _ _ _ (moduleChartShiftComparison ℳ W n) this)).toLinearEquiv).bijective
  · let P := (associatedModuleSheaf (s.sectionRingGrading W.1)
      (shiftedGrading (sectionModuleGrading ℳ W.1) n)).val.presheaf
    have : IsIso (P.map (homOfLE (le_top : V ≤ ⊤)).op) :=
      @Functor.map_isIso _ _ _ _ _ _ P _ (@isIso_op _ _ _ _ _ hi)
    exact ConcreteCategory.bijective_of_isIso (P.map (homOfLE (le_top : V ≤ ⊤)).op)

/-! ### Large degrees -/

/-- Let $W$ be an affine open subset with $\Gamma(W, \mathcal{O}_X)$ Noetherian, over which
$\mathcal{A}_0$ is finite, $\mathcal{A}$ is of finite type over $\mathcal{A}_0$ and generated in
degree one, and $\Gamma(W, \mathcal{M})$ is a finite module over $\Gamma(W, \mathcal{A})$.  Then
$\Gamma(W, \mathcal{M}_n) \to \Gamma(\pi^{-1}(W), (\mathcal{M}(n))^{\sim})$ is bijective for
$n \gg 0$ (`exists_bijective_degreeNToGlobalSections_of_finite`, [Stacks, Tag 0AG7]). -/
theorem exists_forall_bijective_degreePushforwardHom_app (W : s.base.affineOpens)
    [IsNoetherianRing Γ(s.base, W.1)]
    (h₀ : (show Γ(s.base, W.1) →+* s.sectionRingGrading W.1 0 from
      (s.sectionRingZeroMap W.1).hom).Finite)
    (h₁ : Algebra.FiniteType (s.sectionRingGrading W.1 0) (s.sectionRing W.1))
    (hgen : s.IsLocallyDegreeOneGenerated W.1)
    [Module.Finite (s.sectionRing W.1) (sectionModule ℳ W.1)] :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, Function.Bijective ((degreePushforwardHom ℳ n).val.app (op W.1)).hom := by
  have : IsNoetherianRing (s.sectionRingGrading W.1 0) := by
    let _ := (show Γ(s.base, W.1) →+* s.sectionRingGrading W.1 0 from
      (s.sectionRingZeroMap W.1).hom).toAlgebra
    have : Module.Finite Γ(s.base, W.1) (s.sectionRingGrading W.1 0) := h₀
    exact IsNoetherianRing.of_finite Γ(s.base, W.1) _
  obtain ⟨t, ht, htop⟩ := Algebra.FiniteType.exists_finset_subset_adjoin_eq_top
    (s.adjoin_sectionRingGrading_one_eq_top W.1 W.2 hgen)
  obtain ⟨n₀, hn₀⟩ := exists_bijective_degreeNToGlobalSections_of_finite
      (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)
      (fun i ↦ (t.equivFin.symm i : s.sectionRing W.1))
      (fun i ↦ ht (t.equivFin.symm i).2) (by
        rw [← htop]; congr 1
        ext x
        exact ⟨by rintro ⟨i, rfl⟩; exact (t.equivFin.symm i).2,
          fun hx ↦ ⟨t.equivFin ⟨x, hx⟩, by simp⟩⟩)
  exact ⟨n₀, fun n hn ↦ (bijective_degreePushforwardHom_app_iff ℳ W n).2 (hn₀ n hn)⟩

/-- Let $X$ be a Noetherian scheme, $\mathcal{A}$ a quasi-coherent graded algebra generated in
degree one with $\mathcal{A}_0$ finite over $\mathcal{O}_X$ and $\mathcal{A}$ of finite type over
$\mathcal{A}_0$, and $\mathcal{M}$ a graded module with quasi-coherent pieces such that every point
of $X$ has an affine open neighborhood $W$ with $\Gamma(W, \mathcal{M})$ finite over
$\Gamma(W, \mathcal{A})$.  Then $\mathcal{M}_m \to \pi_*(\mathcal{M}(m))^{\sim}$ is an isomorphism
for $m \gg 0$. -/
theorem exists_forall_isIso_degreePushforwardHom_of_finite [IsNoetherian s.base]
    (h₀ : s.IsDegreeZeroFiniteType) (h₁ : s.IsFiniteTypeOverDegreeZero)
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1)
    (hℳ : ∀ x : s.base, ∃ W : s.base.affineOpens, x ∈ W.1 ∧
      Module.Finite (s.sectionRing W.1) (sectionModule ℳ W.1)) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, IsIso (degreePushforwardHom ℳ m) := by
  choose W hxW hW using hℳ
  have hn (x : s.base) : ∃ n₀ : ℤ, ∀ n ≥ n₀,
      Function.Bijective ((degreePushforwardHom ℳ n).val.app (op (W x).1)).hom :=
    have := hW x
    have : IsNoetherianRing Γ(s.base, (W x).1) := IsLocallyNoetherian.component_noetherian (W x)
    exists_forall_bijective_degreePushforwardHom_app ℳ (W x) (h₀ _ (W x).2) (h₁ _ (W x).2) (hgen _)
  choose n hn using hn
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ ((W x).1 : Set s.base))
    fun x ↦ (W x).1.2.mem_nhds (hxW x)
  obtain ⟨m₀, hm₀⟩ := (t.image n).bddAbove
  have := isSeparated_relativeProjToBase s
  have := quasiCompact_relativeProj s (.inl h₁)
  have := isQuasicoherent_moduleSheaf (s := s)
  refine ⟨m₀, fun m hm ↦ Scheme.Modules.isIso_of_forall_exists_bijective _ fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, x ∈ (W y).1 := by
    simpa using ht.ge (Set.mem_univ x)
  exact ⟨W y, hxy, hn y m ((hm₀ (Finset.mem_coe.2 (Finset.mem_image_of_mem n hy))).trans hm)⟩

/-- Let $X$ be a Noetherian scheme, $\mathcal{A}$ a quasi-coherent graded algebra generated in
degree one with $\mathcal{A}_0$ finite over $\mathcal{O}_X$ and $\mathcal{A}$ of finite type over
$\mathcal{A}_0$, and $\mathcal{M}$ a graded module of finite type with quasi-coherent pieces.  Then
$\mathcal{M}_m \to \pi_*(\mathcal{M}(m))^{\sim}$ is an isomorphism for $m \gg 0$, as used
in the proof of [Lan26l, Theorem 5.5] (`thm:global_growth`). -/
theorem exists_forall_isIso_degreePushforwardHom [IsNoetherian s.base]
    (h₀ : s.IsDegreeZeroFiniteType) (h₁ : s.IsFiniteTypeOverDegreeZero)
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1)
    (M : SheafOfModules.GradedModule.{u, u, u} s.algebra)
    [∀ n : ℤ, (M.piece n).IsQuasicoherent] [M.IsFiniteType] :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, IsIso (degreePushforwardHom (leftModule M) m) :=
  exists_forall_isIso_degreePushforwardHom_of_finite (leftModule M) h₀ h₁ hgen
    (exists_affineOpen_finite_sectionModule M)

end Stacks.RelativeProj.Situation
