/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOverPushforwardRing
public import SchemeTheory.MorphismsOfSchemes.Duality.RightAdjointPushforward.AffineSections

/-!
# Traces of affine morphisms

Let $g \colon X \to Y$ be an affine morphism of schemes, $M$ an $\mathcal{O}_X$-module and $N$ an
$\mathcal{O}_Y$-module.  A morphism $\tau \colon g_*M \to N$ is a trace if it identifies $g_*M$ with
$\mathcal{H}om_{\mathcal{O}_Y}(g_*\mathcal{O}_X, N)$ such that $\tau$ is the evaluation at $1$.
This file states the property on affine open subsets and deduces it from an isomorphism of
$g_*\mathcal{O}_X$-modules.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsTrace`: the morphism $g_*M \to N$ is a trace.
* `AlgebraicGeometry.Scheme.Hom.evalOneOfIso`: the evaluation at $1$ of an isomorphism
  $g_*M \cong \mathcal{H}om(g_*\mathcal{O}_X, N)$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_top`: on an affine scheme, the morphisms
  from a quasi-coherent module are the linear maps of the global sections.
* `AlgebraicGeometry.Scheme.Hom.isTrace_evalOneOfIso`: the evaluation at $1$ of an isomorphism
  $g_*M \cong \mathcal{H}om(g_*\mathcal{O}_X, N)$ of $g_*\mathcal{O}_X$-modules is a trace.

## References

* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

private theorem existsUnique_hom_app_top_spec {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] (h : Γ(M, ⊤) →+ Γ(N, ⊤))
    (hh : ∀ (r : Γ(Spec R, ⊤)) (a : Γ(M, ⊤)), h (r • a) = r • h a) :
    ∃! φ : M ⟶ N, ∀ a, φ.app ⊤ a = h a := by
  have := isIso_fromTildeΓ_of_isQuasicoherent M
  let G := moduleSpecΓFunctor (R := R)
  have aux (A B : ModuleCat.{u} R) (l : A → B) (h₁ : ∀ a b, l (a + b) = l a + l b)
      (h₂ : ∀ (r : R) a, l (r • a) = r • l a) : ∃ l' : A ⟶ B, ∀ a, l'.hom a = l a :=
    ⟨ModuleCat.ofHom { toFun := l, map_add' := h₁, map_smul' := h₂ }, fun _ ↦ rfl⟩
  obtain ⟨h', hh'⟩ := aux (G.obj M) (G.obj N) h (fun a b ↦ h.map_add a b)
    (fun r a ↦ hh ((StructureSheaf.globalSectionsIso R).hom.hom r) a)
  have key : Function.Bijective fun φ : M ⟶ N ↦ G.map φ := by
    refine (Function.Bijective.of_comp_iff'
      ((tilde.adjunction (R := R)).homEquiv (G.obj M) N).symm.bijective _).1 ?_
    have : (⇑((tilde.adjunction (R := R)).homEquiv (G.obj M) N).symm ∘ fun φ : M ⟶ N ↦ G.map φ) =
        fun φ ↦ (tilde.adjunction (R := R)).counit.app M ≫ φ := by
      funext φ
      exact ((tilde.adjunction (R := R)).homEquiv_counit _ _ _).trans
        ((tilde.adjunction (R := R)).counit.naturality φ)
    rw [this]
    have : IsIso ((tilde.adjunction (R := R)).counit.app M) := ‹IsIso M.fromTildeΓ›
    exact (asIso ((tilde.adjunction (R := R)).counit.app M)).homFromEquiv.symm.bijective
  obtain ⟨φ, hφ, huniq⟩ := key.existsUnique h'
  refine ⟨φ, fun a ↦ (congrArg (fun q : G.obj M ⟶ G.obj N ↦ q.hom a) hφ).trans (hh' a),
    fun ψ hψ ↦ huniq ψ ?_⟩
  ext a
  exact (hψ a).trans (hh' a).symm

/-- For a quasi-coherent module $M$ and a module $N$ on an affine scheme, every linear map
$\Gamma(W, M) \to \Gamma(W, N)$ is induced by a unique morphism $M \to N$ ([Stacks, Tag 01I7]). -/
theorem existsUnique_hom_app_top {W : Scheme.{u}} [IsAffine W] (M N : W.Modules)
    [M.IsQuasicoherent]
    (h : Γ(M, ⊤) →+ Γ(N, ⊤)) (hh : ∀ (r : Γ(W, ⊤)) (a : Γ(M, ⊤)), h (r • a) = r • h a) :
    ∃! φ : M ⟶ N, ∀ a, φ.app ⊤ a = h a := by
  let e := W.isoSpec
  have hV : e.inv ''ᵁ ⊤ = ⊤ := by simp
  revert h
  rw [← hV]
  intro h hh
  have := isQuasicoherent_restrictFunctor e.inv M
  let E : W.Modules ≌ (Spec Γ(W, ⊤)).Modules :=
    CategoryTheory.Equivalence.mk (restrictFunctor e.inv) (restrictFunctor e.hom)
      (((restrictFunctorComp e.hom e.inv).symm ≪≫ restrictFunctorCongr e.hom_inv_id ≪≫
        restrictFunctorId).symm)
      ((restrictFunctorComp e.inv e.hom).symm ≪≫ restrictFunctorCongr e.inv_hom_id ≪≫
        restrictFunctorId)
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_hom_app_top_spec
    ((restrictFunctor e.inv).obj M) ((restrictFunctor e.inv).obj N) h
    (fun r a ↦ hh ((e.inv.appIso ⊤).inv r) a)
  obtain ⟨χ, rfl⟩ : ∃ χ : M ⟶ N, (restrictFunctor e.inv).map χ = φ :=
    ⟨_, E.fullyFaithfulFunctor.map_preimage φ⟩
  exact ⟨χ, fun a ↦ hφ a, fun ψ hψ ↦
    E.fullyFaithfulFunctor.map_injective (huniq (E.functor.map ψ) hψ)⟩

end Modules

namespace Hom

open Scheme.Modules RingedSpaceModuleAdjunction DCAG.AlgebraicGeometry.AffineQcohPushforward
  DCAG.PresheafOfModules.CoextendScalars

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (N : Y.Modules)

/-- The value over $V \subseteq U$ of a section over $U$ of $\mathcal{H}om(g_*\mathcal{O}_X, N)$. -/
private def evalSection {U V : Y.Opens} (hVU : V ≤ U)
    (ψ : coextSec g.toRingCatSheafHom.hom N.val (op U)) :
    Γ(X, g ⁻¹ᵁ V) →+ Γ(N, V) :=
  (((PresheafOfModules.toPresheaf _).map ψ).app (op (Over.mk (homOfLE hVU)))).hom

/-- The sections of $\mathcal{H}om(g_*\mathcal{O}_X, N)$ over an affine open subset $U$ are the
linear maps of the sections over $U$. -/
private theorem existsUnique_evalSection [IsAffineHom g] {U V : Y.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ U) (hV : U.ι ''ᵁ ⊤ = V) (h : Γ(X, g ⁻¹ᵁ V) →+ Γ(N, V))
    (hh : ∀ (r : Γ(Y, V)) (a : Γ(X, g ⁻¹ᵁ V)), h (g.app V r * a) = r • h a) :
    ∃! ψ : coextSec g.toRingCatSheafHom.hom N.val (op U), evalSection g N hVU ψ = h := by
  subst hV
  have : IsAffine U := hU
  have := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have : ((pushforward g).obj (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom g _
  have := isQuasicoherent_restrictFunctor U.ι
    ((pushforward g).obj (SheafOfModules.unit X.ringCatSheaf))
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_hom_app_top
    ((Modules.restrictFunctor U.ι).obj ((pushforward g).obj (SheafOfModules.unit X.ringCatSheaf)))
    ((Modules.restrictFunctor U.ι).obj N) h (fun r a ↦ hh ((U.ι.appIso ⊤).inv r) a)
  obtain ⟨ψ, rfl⟩ := (coextSecToHom g N U).surjective φ
  exact ⟨ψ, AddMonoidHom.ext hφ, fun ψ' hψ' ↦ (coextSecToHom g N U).injective
    (huniq _ fun a ↦ DFunLike.congr_fun hψ' a)⟩

/-- A morphism $\tau \colon g_*M \to N$ is a **trace** if, for every affine open subset $U$, every
$\Gamma(U, \mathcal{O}_Y)$-linear map from $\Gamma(g^{-1}U, \mathcal{O}_X)$ to $\Gamma(U, N)$ is
$a \mapsto \tau(as)$ for a unique section $s$ of $M$ over $g^{-1}U$: it identifies $g_*M$ with
$\mathcal{H}om(g_*\mathcal{O}_X, N)$, and $\tau$ is the evaluation at $1$. -/
def IsTrace {M : X.Modules} {N : Y.Modules} (τ : (pushforward g).obj M ⟶ N) : Prop :=
  ∀ U : Y.Opens, IsAffineOpen U → ∀ h : Γ(X, g ⁻¹ᵁ U) →+ Γ(N, U),
    (∀ (r : Γ(Y, U)) (a : Γ(X, g ⁻¹ᵁ U)), h (g.app U r * a) = r • h a) →
      ∃! s : Γ(M, g ⁻¹ᵁ U), ∀ a : Γ(X, g ⁻¹ᵁ U), τ.app U (a • s) = h a

/-- An isomorphism $\delta \colon g_*M \to \mathcal{H}om(g_*\mathcal{O}_X, N)$ of
$g_*\mathcal{O}_X$-modules, followed by the evaluation at $1$. -/
def evalOneOfIso {M : X.Modules} {N : Y.Modules}
    (δ : (pushforwardModules g.base X.ringCatSheaf).obj M ≅ (homSheaf g.toRingCatSheafHom).obj N) :
    (pushforward g).obj M ⟶ N :=
  (SheafOfModules.restrictScalars g.toRingCatSheafHom).map δ.hom ≫
    (restrictScalarsHomAdjunction g.toRingCatSheafHom).counit.app N

/-- An isomorphism $g_*M \cong \mathcal{H}om(g_*\mathcal{O}_X, N)$ of $g_*\mathcal{O}_X$-modules,
followed by the evaluation at $1$, is a trace. -/
theorem isTrace_evalOneOfIso [IsAffineHom g] {M : X.Modules} {N : Y.Modules}
    (e : (pushforwardModules g.base X.ringCatSheaf).obj M ≅ (homSheaf g.toRingCatSheafHom).obj N) :
    g.IsTrace (evalOneOfIso g e) := by
  intro U hU h hh
  have key (s : Γ(M, g ⁻¹ᵁ U)) (a : Γ(X, g ⁻¹ᵁ U)) :
      Modules.Hom.app ((SheafOfModules.restrictScalars g.toRingCatSheafHom).map e.hom ≫
        (restrictScalarsHomAdjunction g.toRingCatSheafHom).counit.app N) U (a • s) =
        evalSection g N le_rfl (e.hom.val.app (op U) s) a := by
    refine Eq.trans ?_ (invSecVal_smul g.toRingCatSheafHom.hom N.val (op U) a
      (e.hom.val.app (op U) s))
    exact congrArg (invSecVal g.toRingCatSheafHom.hom N.val (op U))
      ((e.hom.val.app (op U)).hom.map_smul a s)
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_evalSection g N hU le_rfl (by simp) h hh
  have h₁ (t) : e.hom.val.app (op U) (e.inv.val.app (op U) t) = t :=
    congrArg (fun q : (homSheaf g.toRingCatSheafHom).obj N ⟶ _ ↦ q.val.app (op U) t) e.inv_hom_id
  have h₂ (t) : e.inv.val.app (op U) (e.hom.val.app (op U) t) = t :=
    congrArg (fun q : (pushforwardModules g.base X.ringCatSheaf).obj M ⟶ _ ↦
      q.val.app (op U) t) e.hom_inv_id
  refine ⟨e.inv.val.app (op U) ψ, fun a ↦ ?_, fun s hs ↦ ?_⟩
  · exact (key _ a).trans ((congrArg (fun t ↦ evalSection g N le_rfl t a) (h₁ ψ)).trans
      (DFunLike.congr_fun hψ a))
  · exact (h₂ s).symm.trans (congrArg (fun t ↦ e.inv.val.app (op U) t)
      (huniq (e.hom.val.app (op U) s) (AddMonoidHom.ext fun a ↦ (key s a).symm.trans (hs a))))

end Hom

end AlgebraicGeometry.Scheme
