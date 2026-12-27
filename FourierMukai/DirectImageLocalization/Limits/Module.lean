/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Limits.Hom
public import FourierMukai.ForMathlib.AlgebraicGeometry.AffineLimit
public import StacksFrontier.AlgebraicGeometry.Quot.CoherentStackLimitSystem
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FinitePresentationModuleColimitTheorem
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.StagesColimitRingCocone
public import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedPushforward

/-!
# Coherent modules over a filtered colimit of rings

Let `f : Y ⟶ Spec R` be a morphism of finite type from a Noetherian algebraic space, and `(R_j)` a
directed system of Noetherian `R`-algebras with Noetherian colimit `R_∞`.  The algebraic space
`Y_∞ = Y ×_{Spec R} Spec R_∞` is the limit of the `Y_j = Y ×_{Spec R} Spec R_j`, and every coherent
module on `Y_∞` is the pullback of a coherent module on some `Y_j`.

## Main results

* `FourierMukai.DirectImageLocalization.exists_iso_modulePullback_baseChangeSystem_proj`: coherent
  modules descend to a stage.

## References

* [Lan26m] P. Lank, Lemma 2.15.
* [Stacks] The Stacks Project, Tag 07V7.

## Tags

limit, coherent module, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver CategoryTheory.PullbackData
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange

namespace FourierMukai.DirectImageLocalization

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J] (T : LimitSystem U J)
  (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
  [hT₁ : ∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
  [hT₂ : IsAffine ((toScheme B S hS).obj T.limit)]

/-- The affine schemes of a system, as a functor to the affine objects of the site. -/
private noncomputable abbrev affineFunctor : Jᵒᵖ ⥤ BigAffineFppf B S hS :=
  ObjectProperty.lift _ (T.functor hT₀) fun j ↦ hT₁ j.unop

/-- The cone of the affine schemes of a system. -/
private noncomputable abbrev affineCone : Cone (affineFunctor T hT₀) where
  pt := ⟨T.limit, hT₂⟩
  π.app j := ObjectProperty.homMk (T.proj j.unop)
  π.naturality _ _ h := ObjectProperty.hom_ext _ ((T.cone hT₀).π.naturality h)

/-- If the ring of the vertex is the colimit of the rings of the stages, then the vertex is the
limit of the stages in schemes. -/
private theorem nonempty_isLimit_toScheme (hT : Stacks.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x)) :
    Nonempty (IsLimit ((BigAffineFppf.toScheme B S hS).mapCone (affineCone T hT₀))) := by
  let c := (BigAffineFppf.toScheme B S hS).mapCone (affineCone T hT₀)
  have (j : Jᵒᵖ) : IsAffine ((affineFunctor T hT₀ ⋙ BigAffineFppf.toScheme B S hS).obj j) :=
    hT₁ j.unop
  have : IsAffine c.pt := hT₂
  obtain ⟨hc⟩ := Stacks.IsStagesColimit.nonempty_isColimit _
    (Scheme.Γ.mapCocone (coconeRightOpOfCone c)) hT
  exact Scheme.nonempty_isLimit_of_isColimit_Γ c hc

variable {Y : AlgebraicSpaces B S hS} (f : Y ⟶ Affine.space U)

/-- The system `(Y_j)`, as a functor to the presheaves on the site. -/
private noncomputable abbrev spaceFunctor : Jᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (baseChangeSystem f T).functor (baseChangeSystem_transition_self f T hT₀) ⋙ ObjectProperty.ι _

/-- The cone of the system `(Y_j)`, with vertex `Y_∞`. -/
private noncomputable abbrev spaceCone : Cone (spaceFunctor T hT₀ f) :=
  (ObjectProperty.ι _).mapCone
    ((baseChangeSystem f T).cone (baseChangeSystem_transition_self f T hT₀))

/-- The projections `Y_j ⟶ Spec R_j`, as a morphism of systems. -/
private noncomputable def spaceToAffine :
    spaceFunctor T hT₀ f ⟶ affineFunctor T hT₀ ⋙ affineYoneda B S hS where
  app j := (baseChangeSystemSnd f T j.unop).hom
  naturality _ _ h := congrArg (·.hom) (isPullback_baseChangeSystem_transition f T h.unop.le).w

omit [IsDirectedOrder J] [Nonempty J] hT₂ in
private theorem isPullback_spaceToAffine {j k : Jᵒᵖ} (h : j ⟶ k) :
    IsPullback ((spaceFunctor T hT₀ f).map h) ((spaceToAffine T hT₀ f).app j)
      ((spaceToAffine T hT₀ f).app k) ((affineFunctor T hT₀ ⋙ affineYoneda B S hS).map h) :=
  AlgebraicSpaces.isPullback_hom B S hS (isPullback_baseChangeSystem_transition f T h.unop.le)

/-- The algebraic space `Y_∞` is the limit of the `Y_j`. -/
private theorem nonempty_isLimit_spaceCone (hT : Stacks.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x)) :
    Nonempty (IsLimit (spaceCone T hT₀ f)) := by
  obtain ⟨hc⟩ := nonempty_isLimit_toScheme T hT₀ hT
  let j₀ : J := Classical.arbitrary J
  exact ⟨isLimitOfCartesian (spaceToAffine T hT₀ f) (isPullback_spaceToAffine T hT₀ f)
    (isLimit_affineYoneda_mapCone_of_isLimit_toScheme _ _ hc) (spaceCone T hT₀ f)
    (baseChangeSystemLimitSnd f T).hom
    (fun j ↦ congrArg (·.hom) (isPullback_baseChangeSystem_proj f T j.unop).w) (.op j₀)
    (AlgebraicSpaces.isPullback_hom B S hS (isPullback_baseChangeSystem_proj f T j₀))⟩

include hT₀ in
/-- **Lemma 2.15** (`lem:limits-descent`), (b): let `f : Y ⟶ Spec R` be a morphism of finite type
from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed system of
Noetherian affine schemes `Spec R_j` over `Spec R`, whose vertex is the spectrum of the Noetherian
ring `R_∞ = colim R_j`.  Every coherent module on `Y_∞` is isomorphic to the pullback of a coherent
module on some `Y_j`.

Source statement: For every coherent $\mathcal{O}_{Y_\infty}$-module $\mathcal{F}$, there exist
$\mu \in \Lambda$ and a coherent $\mathcal{O}_{Y_\mu}$-module $\mathcal{G}$ with
$\mathcal{F} \cong p_{\mu\infty}^\ast\mathcal{G}$.

The transition maps need not be flat.  This is part of Tag 07V7
(`AlgebraicGeometry.Space.finitePresentationModule_isColimit_of_isLimit`). -/
@[paper Lan26m "lem:limits-descent" "(b)"]
theorem exists_iso_modulePullback_baseChangeSystem_proj [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    (hT : Stacks.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)
    {F : Space.Modules.{u, u} B S hS (baseChangeSystem f T).limit.1 (baseChangeSystem f T).limit.2}
    (hF : coh _ F) :
    ∃ (j : J) (G : Space.Modules.{u, u} B S hS ((baseChangeSystem f T).stage j).1
      ((baseChangeSystem f T).stage j).2), coh _ G ∧
        Nonempty (F ≅ (modulePullback B S hS ((baseChangeSystem f T).proj j)).obj G) := by
  have hN (j) := isNoetherianSpace_of_isPullback_of_isFiniteType
    (isPullback_baseChangeSystem_toBase f T j) hY hf
  have hN' : IsNoetherianSpace (baseChangeSystem f T).limit :=
    isNoetherianSpace_of_isPullback_of_isFiniteType
      (isPullback_baseChangeSystem_limitToBase f T) hY hf
  have := Fact.mk hN'.2.2
  obtain ⟨hc⟩ := nonempty_isLimit_toScheme T hT₀ hT
  obtain ⟨hl⟩ := nonempty_isLimit_spaceCone T hT₀ f hT
  have haff {i j : Jᵒᵖ} (h : i ⟶ j) : IsAffineHom B S hS ((spaceFunctor T hT₀ f).map h) :=
    IsAffineHom.of_isPullback (isPullback_spaceToAffine T hT₀ f h).flip
      (isAffineHom_yoneda_map B S hS (T.transition h.unop.le))
  rw [coh_eq_isCoherent] at hF
  obtain ⟨j, G, hG, e⟩ := (finitePresentationModule_isColimit_of_isLimit B S hS
    B.contains_terminal (spaceFunctor T hT₀ f) (fun j ↦ ((baseChangeSystem f T).stage j.unop).2)
    (spaceCone T hT₀ f) (baseChangeSystem f T).limit.2 haff (fun j ↦ (hN j.unop).1)
    (fun j ↦ (hN j.unop).2.1) hl (siteContainsBaseChangeLimits_of_cartesian
      (spaceToAffine T hT₀ f) (isPullback_spaceToAffine T hT₀ f)
      (siteContainsBaseChangeLimits_affineYoneda _ _ hc))).2.2 F
      ((isCoherent_iff_isFinitePresentationOnSite B S hS _ _ F).1 hF)
  have : Fact (HasEtaleLocalProperty B S hS
      (stageAlgebraicSpace B S hS (spaceFunctor T hT₀ f)
        (fun j ↦ ((baseChangeSystem f T).stage j.unop).2) j).obj
      fun V : Scheme.{u} ↦ IsLocallyNoetherian V) := ⟨(hN j.unop).2.2⟩
  refine ⟨j.unop, G, ?_, e⟩
  rw [coh_eq_isCoherent]
  exact (isCoherent_iff_isFinitePresentationOnSite B S hS _ _ G).2 hG

end FourierMukai.DirectImageLocalization
