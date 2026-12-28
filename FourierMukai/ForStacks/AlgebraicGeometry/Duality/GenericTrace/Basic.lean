/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.CohomologyTrace.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.GenericTrace.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.GenericPoint
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.GenericFibre
import StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionUpperShriekDualizing
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# Duality for a finite morphism at the generic points

## Main definitions

* `AlgebraicGeometry.genericTrace`: the trace on the product of the generic stalks.

## Main results

* `AlgebraicGeometry.isTraceFamily_iff`: `IsTraceFamily` in terms of `genericTrace`.
* `AlgebraicGeometry.eq_zero_of_forall_genericTrace_smul_eq_zero` and
  `AlgebraicGeometry.exists_forall_genericTrace_smul_eq`: the product of the generic stalks of
  $H^m(g^!\omega)$ is the module of linear maps to the generic stalk of $H^m(\omega)$.
-/

public section

open CategoryTheory TopologicalSpace Stacks.ModuleSkyscraper
open Stacks.ModuleStalkSpecialization (exists_germ_smul_eq_germ)
open Stacks.Duality AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open Stacks.Duality.FiniteTrace

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V]
  [QuasiSeparatedSpace V] {ω : quasiCoherentDerivedCategory W}

variable [IsNormal W] [IsNoetherian W] [IsNoetherian V] [IsNormal V] (g : V ⟶ W) [IsFinite g]
  (hg : IsMaximallyDominating g) (m : ℤ)

/-- The generic stalk of $H^m(\mathbf{R}g_*L)$ is the product of the generic stalks of $H^m(L)$. -/
noncomputable def genericCohomologyPushforwardStalkEquiv (L : quasiCoherentDerivedCategory V) :
    (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj L).obj m) ≃+
      ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj (cohomologySheaf L.obj m) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun ζ ↦ genericPushforwardStalkMap g hg L m ζ)
    ⟨fun _ _ h ↦ (existsUnique_genericPushforwardStalkMap_eq g hg L m _).unique
      (fun ζ ↦ congrFun h ζ) fun _ ↦ rfl,
      fun t ↦ (existsUnique_genericPushforwardStalkMap_eq g hg L m t).exists.imp
        fun _ h ↦ funext h⟩

/-- The map that the trace $\mathbf{R}g_*g^!\omega \to \omega$ induces from the product of the
generic stalks of $H^m(g^!\omega)$ to the generic stalk of $H^m(\omega)$. -/
noncomputable def genericTrace :
    (∀ ζ : genericPoints V,
      (modulesStalkFunctor V ζ.1).obj (cohomologySheaf ((properShriek g).obj ω).obj m)) →+
      (modulesStalkFunctor W (genericPoint W)).obj (cohomologySheaf ω.obj m) :=
  ((modulesStalkFunctor W (genericPoint W)).map
    ((DerivedCategory.homologyFunctor W.Modules m).map
      ((qcqsTrace g).app ω).hom)).hom.toAddMonoidHom.comp
        (genericCohomologyPushforwardStalkEquiv g hg m ((properShriek g).obj ω)).symm.toAddMonoidHom

variable {m} {t : ∀ ζ : genericPoints V,
      (modulesStalkFunctor V ζ.1).obj (cohomologySheaf ((properShriek g).obj ω).obj m)}

/-- The defining property of `genericTrace`. -/
theorem genericTrace_eq {u : (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj ((properShriek g).obj ω)).obj m)}
    (h : ∀ ζ, genericPushforwardStalkMap g hg _ m ζ u = t ζ) :
    genericTrace g hg m t = (modulesStalkFunctor W (genericPoint W)).map
      ((DerivedCategory.homologyFunctor W.Modules m).map ((qcqsTrace g).app ω).hom) u :=
  congrArg _ ((genericCohomologyPushforwardStalkEquiv g hg m _).symm_apply_eq.2 (funext h).symm)

variable (t) in
/-- `genericTrace` is linear over the function field of `W`. -/
theorem genericTrace_smul (k : W.functionField) :
    genericTrace g hg m ((g.functionFieldPullback hg k : V.GenericFunctions) • t) =
      k • genericTrace g hg m t := by
  obtain ⟨u, hu, -⟩ := existsUnique_genericPushforwardStalkMap_eq g hg
    ((properShriek g).obj ω) m t
  rw [genericTrace_eq g hg hu]
  refine (genericTrace_eq g hg (u := k • u) fun ζ ↦ ?_).trans (_root_.map_smul _ k u)
  exact (genericPushforwardStalkMap_smul g hg _ m ζ k u).trans (congrArg _ (hu ζ))

/-- The relation `IsTraceFamily` in terms of `genericTrace`. -/
theorem isTraceFamily_iff {φ : letI : Algebra W.functionField V.GenericFunctions :=
        (g.functionFieldPullback hg).hom.toAlgebra
      V.GenericFunctions →ₗ[W.functionField]
        (modulesStalkFunctor W (genericPoint W)).obj (cohomologySheaf ω.obj m)} :
    IsTraceFamily g hg m t φ ↔ ∀ l : V.GenericFunctions, genericTrace g hg m (l • t) = φ l := by
  refine ⟨fun h l ↦ ?_, fun h l u hu ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_genericPushforwardStalkMap_eq g hg
      ((properShriek g).obj ω) m (l • t)
    exact (genericTrace_eq g hg hu).trans
      (h l u fun ζ ↦ ⟨apply_specializes_genericPoint g hg ζ, hu ζ⟩)
  · exact (genericTrace_eq g hg fun ζ ↦ (hu ζ).2).symm.trans (h l)

variable {U : W.Opens} [Nonempty U] (hη : genericPoint W ∈ U)

/-- `genericTrace` on the germs of a section of $H^m(g^!\omega)$ over $g^{-1}U$. -/
theorem genericTrace_germ
    (n : Γ(cohomologySheaf ((properShriek g).obj ω).obj m, g ⁻¹ᵁ U)) :
    genericTrace g hg m (fun ζ ↦ (cohomologySheaf ((properShriek g).obj ω).obj
        m).presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) n) =
      (cohomologySheaf ω.obj m).presheaf.germ U _ hη ((cohomologyTrace g ω m).app U n) := by
  let E := (cohomologyPushforwardMap g m).app ((properShriek g).obj ω).obj
  let q := (inv E).app U n
  have hq : E.app U q = n :=
    ConcreteCategory.congr_hom (congrArg (fun χ ↦ Scheme.Modules.Hom.app χ U)
      (IsIso.inv_hom_id E)) n
  refine (genericTrace_eq g hg (u := (cohomologySheaf ((pushforwardQCoh g).obj
    ((properShriek g).obj ω)).obj m).presheaf.germ U _ hη q) fun ζ ↦ ?_).trans ?_
  · exact (genericPushforwardStalkMap_germ g hg _ m ζ hη q).trans (congrArg _ hq)
  · exact modulesStalkFunctor_map_germ _ _ _ _ _

/-- Duality at the generic points, injectivity: a family `t` with zero trace after multiplication
with every rational function on `V` is zero.  On the affine open subset `U` the complex `ω`
starts in degree `m`. -/
theorem eq_zero_of_forall_genericTrace_smul_eq_zero (hU : IsAffineOpen U)
    (hb : DerivedCategoryB.IsBoundedBelow ω.obj) [((restrictU U).obj ω).obj.IsGE m]
    (hinj : ∀ a : Γ(cohomologySheaf ω.obj m, U),
      (cohomologySheaf ω.obj m).presheaf.germ U _ hη a = 0 → a = 0)
    (h : ∀ l : V.GenericFunctions, genericTrace g hg m (l • t) = 0) : t = 0 := by
  let N := cohomologySheaf ((properShriek g).obj ω).obj m
  have hN : N.IsQuasicoherent := ((properShriek g).obj ω).2 m
  have hm (ζ) := genericPoints_mem_preimage g hg (U := U) ζ
  obtain ⟨b, hb0, n, hn⟩ := exists_app_smul_eq_germ g hg hU N t
  have hn0 : n = 0 := by
    refine eq_zero_of_forall_cohomologyTrace_smul_eq_zero g U ω m hb hU n fun c ↦ hinj _ ?_
    refine (genericTrace_germ g hg hη (c • n)).symm.trans ((congrArg _ (funext fun ζ ↦ ?_)).trans
      (h fun ζ ↦ V.presheaf.germ _ ζ.1 (hm ζ) c * V.presheaf.germ _ ζ.1 (hm ζ) (g.app U b)))
    exact (germ_smul N (hm ζ) c n).trans ((congrArg _ (hn ζ).symm).trans (smul_smul _ _ _))
  funext ζ
  have h1 := (hn ζ).trans ((congrArg _ hn0).trans (map_zero _))
  refine (IsUnit.smul_eq_zero ?_).1 h1
  rw [← functionFieldPullback_germ g hg hη b ζ]
  exact (((germ_genericPoint_ne_zero hη hb0).isUnit.map (g.functionFieldPullback hg).hom).map
    (Pi.evalRingHom (fun ζ : genericPoints V ↦ V.presheaf.stalk ζ.1) ζ))

omit [CompactSpace W] [QuasiSeparatedSpace W] [IsNormal W] [IsNoetherian W] in
/-- A map from a finite module over the functions on `U` to the generic stalk of `F` has values in
the sections over `U`, up to one denominator. -/
theorem exists_forall_smul_eq_germ (hU : IsAffineOpen U)
    (F : W.Modules) [F.IsQuasicoherent] {C : Type*} [AddCommGroup C] [Module Γ(W, U) C]
    [Module.Finite Γ(W, U) C] (θ : C →+ (modulesStalkFunctor W (genericPoint W)).obj F)
    (hθ : ∀ (b : Γ(W, U)) c, θ (b • c) = W.presheaf.germ U _ hη b • θ c) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ ∀ c, ∃ a : Γ(F, U),
      W.presheaf.germ U _ hη b • θ c = F.presheaf.germ U _ hη a := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Γ(W, U)) (M := C)
  choose a b hb hab using fun c ↦ exists_germ_smul_eq_germ F hU hη (θ c)
  have hb0 (c) : b c ≠ 0 := fun h ↦ hb c (h ▸ zero_mem _)
  refine ⟨∏ c ∈ S, b c, Finset.prod_ne_zero_iff.2 fun c _ ↦ hb0 c, fun c ↦ ?_⟩
  have hc : c ∈ Submodule.span Γ(W, U) (S : Set C) := hS ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    refine ⟨(∏ d ∈ S.erase c, b d) • a c, ?_⟩
    refine Eq.trans ?_ (germ_smul F hη _ (a c)).symm
    rw [← Finset.prod_erase_mul S b hc, map_mul, mul_smul]
    exact congrArg _ (hab c)
  | zero => exact ⟨0, by rw [map_zero, map_zero, smul_zero]; rfl⟩
  | add c d _ _ hc hd =>
    obtain ⟨a, ha⟩ := hc
    obtain ⟨a', ha'⟩ := hd
    exact ⟨a + a', by rw [map_add, map_add, smul_add, ha, ha']; rfl⟩
  | smul x c _ hc =>
    obtain ⟨a, ha⟩ := hc
    refine ⟨x • a, ?_⟩
    rw [hθ, smul_comm, ha]
    exact (germ_smul F hη x a).symm

omit [CompactSpace W] [QuasiSeparatedSpace W] [IsNormal W] [IsNoetherian W] in
/-- If the sections of `F` over `U` inject into the generic stalk, then a semilinear map from a
finite module to the generic stalk of `F` comes from a linear map to the sections, up to a
denominator. -/
theorem exists_linearMap_smul_eq_germ (hU : IsAffineOpen U)
    (F : W.Modules) [F.IsQuasicoherent] {C : Type*} [AddCommGroup C] [Module Γ(W, U) C]
    [Module.Finite Γ(W, U) C] (θ : C →+ (modulesStalkFunctor W (genericPoint W)).obj F)
    (hθ : ∀ (b : Γ(W, U)) c, θ (b • c) = W.presheaf.germ U _ hη b • θ c)
    (hinj : ∀ a : Γ(F, U), F.presheaf.germ U _ hη a = 0 → a = 0) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ ∃ l : C →ₗ[Γ(W, U)] Γ(F, U), ∀ c,
      W.presheaf.germ U _ hη b • θ c = F.presheaf.germ U _ hη (l c) := by
  obtain ⟨b, hb0, hba⟩ := exists_forall_smul_eq_germ hη hU F θ hθ
  choose l hl using hba
  have hinj' {a a' : Γ(F, U)} (h : (F.presheaf.germ U _ hη a : (modulesStalkFunctor W _).obj F) =
      F.presheaf.germ U _ hη a') : a = a' :=
    sub_eq_zero.1 (hinj _ ((map_sub _ _ _).trans (sub_eq_zero.2 h)))
  refine ⟨b, hb0, { toFun := l, map_add' := fun c d ↦ hinj' ?_, map_smul' := fun x c ↦ hinj' ?_ },
    hl⟩
  · rw [← hl, map_add, smul_add, hl, hl]
    exact (map_add _ _ _).symm
  · refine Eq.trans ?_ (germ_smul F hη x (l c)).symm
    rw [← hl, hθ, smul_comm]
    exact congrArg _ (hl c)

/-- Duality at the generic points, surjectivity: every linear map from the rational functions on `V`
to the generic stalk of $H^m(\omega)$ is $l \mapsto \operatorname{Tr}(l t)$ for a family `t`. -/
theorem exists_forall_genericTrace_smul_eq (hU : IsAffineOpen U)
    (hb : DerivedCategoryB.IsBoundedBelow ω.obj) [((restrictU U).obj ω).obj.IsGE m]
    (hinj : ∀ a : Γ(cohomologySheaf ω.obj m, U),
      (cohomologySheaf ω.obj m).presheaf.germ U _ hη a = 0 → a = 0)
    (φ : V.GenericFunctions →+
      (modulesStalkFunctor W (genericPoint W)).obj (cohomologySheaf ω.obj m))
    (hφ : ∀ (k : W.functionField) l,
      φ ((g.functionFieldPullback hg k : V.GenericFunctions) * l) = k • φ l) :
    ∃ t, ∀ l : V.GenericFunctions, genericTrace g hg m (l • t) = φ l := by
  let N := cohomologySheaf ((properShriek g).obj ω).obj m
  have hG : (cohomologySheaf ω.obj m).IsQuasicoherent := ω.2 m
  have hm (ζ) := genericPoints_mem_preimage g hg (U := U) ζ
  let θ := preimageGerms g hg U
  have hθ (b) : θ (g.app U b) = _ := preimageGerms_app g hg hη b
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have : Module.Finite Γ(W, U) Γ(V, g ⁻¹ᵁ U) := IsFinite.finite_app (f := g) U hU
  obtain ⟨b, hb0, L, hl⟩ := exists_linearMap_smul_eq_germ hη hU (cohomologySheaf ω.obj m)
    (C := Γ(V, g ⁻¹ᵁ U)) (φ.comp θ.toAddMonoidHom) (fun b c ↦ by
      refine (congrArg φ ((map_mul θ (g.app U b) c).trans ?_)).trans (hφ _ (θ c))
      rw [hθ]) hinj
  obtain ⟨n, hn⟩ := exists_cohomologyTrace_smul_eq g U ω m hb hU L
  let b' : W.functionField := W.presheaf.germ U _ hη b
  have hb' : b' ≠ 0 := germ_genericPoint_ne_zero hη hb0
  let n' (ζ : genericPoints V) : (modulesStalkFunctor V ζ.1).obj N := N.presheaf.germ _ ζ.1 (hm ζ) n
  have key (c : Γ(V, g ⁻¹ᵁ U)) : genericTrace g hg m (θ c • n') = b' • φ (θ c) :=
    (congrArg _ (funext fun ζ ↦ (germ_smul N (hm ζ) c n).symm)).trans
      ((genericTrace_germ g hg hη (c • n)).trans ((congrArg _ (hn c)).trans (hl c).symm))
  refine ⟨(g.functionFieldPullback hg b'⁻¹ : V.GenericFunctions) • n', fun x ↦ ?_⟩
  obtain ⟨d, hd, c, hc⟩ := exists_app_mul_eq_germ g hg hU x
  have hc' : θ c = (g.functionFieldPullback hg (W.presheaf.germ U _ hη d) :
      V.GenericFunctions) * x := by
    rw [← hθ]
    exact funext fun ζ ↦ (hc ζ).symm
  refine smul_right_injective _ (germ_genericPoint_ne_zero hη hd) ?_
  beta_reduce
  rw [← hφ, ← hc', ← genericTrace_smul, smul_smul, ← hc', smul_comm, genericTrace_smul, key,
    smul_smul, inv_mul_cancel₀ hb', one_smul]

end AlgebraicGeometry
