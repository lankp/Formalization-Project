/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/PullbackSectionCalculus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CanonicalAffine

/-!
# Morphisms out of a pullback, and the calculus of the canonical identification

A morphism of sheaves of modules out of a pullback `f^*M` is determined by what it does to the
pulled-back sections `AlgebraicGeometry.Scheme.Modules.pullbackSection f M U (f⁻¹U) a`: that is
the adjunction `f^* ⊣ f_*` read on sections, and it is the content of
`hom_ext_of_pullbackSection` below.  Iterating it through the canonical identification
`DCAG.AlgebraicGeometry.ModuleLimits.canHom` gives the same criterion for an iterated
pullback, where the sections to test on are the doubly and triply pulled-back ones.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.doublePullbackSection` and
  `triplePullbackSection`: a section of `F` over `U`, pulled back along two resp. three
  composable morphisms, over the iterated preimage of `U`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_pullbackSection`: two morphisms
  `f^*M ⟶ N` agreeing on every pulled-back section are equal.
* `DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_doublePullbackSection` and
  `hom_ext_of_triplePullbackSection`: the same for an iterated pullback.
* `DCAG.AlgebraicGeometry.ModuleLimits.canHom_val_app_pullbackSection` and
  `canHom_inv_val_app_pullbackSection`: the canonical identification carries an iterated
  pulled-back section to the section pulled back along the composite, at arbitrary opens.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Two utilities on sections -/

/-- Pulling a section back and then restricting to a smaller open is pulling it back to that
open.  Only the open of the *source* shrinks. -/
theorem pullbackSection_shrink {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (V V' : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (hV : V' ≤ V) (h' : V' ≤ f ⁻¹ᵁ U)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullback f).obj M).val.map (homOfLE hV).op
        (pullbackSection f M U V h a)
      = pullbackSection f M U V' h' a := by
  unfold pullbackSection
  refine (PresheafOfModules.map_comp_apply _ (homOfLE h).op (homOfLE hV).op _).symm.trans ?_
  congr 2

/-- The inverse of an isomorphism of sheaves of modules undoes it on sections. -/
theorem inv_val_app_apply {Y : Scheme.{u}} {A B : Y.Modules} (θ : A ⟶ B) [IsIso θ]
    (V : Y.Opens) (x : A.val.obj (op V)) :
    (inv θ).val.app (op V) (θ.val.app (op V) x) = x :=
  congrArg (fun k : A ⟶ A => k.val.app (op V) x) (IsIso.hom_inv_id θ)

/-- If `θ` sends `x` to `y`, then `inv θ` sends `y` back to `x`. -/
private theorem inv_val_app_eq_of_val_app_eq {Y : Scheme.{u}} {A B : Y.Modules} (θ : A ⟶ B)
    [IsIso θ] (V : Y.Opens) (x : A.val.obj (op V)) (y : B.val.obj (op V))
    (h : θ.val.app (op V) x = y) : (inv θ).val.app (op V) y = x :=
  h ▸ inv_val_app_apply θ V x

/-- Precomposing with `inv θ` and evaluating at `y` is evaluating at the preimage `x` of `y`. -/
private theorem inv_comp_val_app_eq {Y : Scheme.{u}} {A B N : Y.Modules} (θ : A ⟶ B) [IsIso θ]
    (α : A ⟶ N) (V : Y.Opens) (x : A.val.obj (op V)) (y : B.val.obj (op V))
    (h : (inv θ).val.app (op V) y = x) : (inv θ ≫ α).val.app (op V) y = α.val.app (op V) x :=
  h ▸ rfl

/-! ### Morphisms out of a pullback are determined on pulled-back sections -/

/-- The adjunction `f^* ⊣ f_*` read on sections: the transpose of `α` acts on a section `a` of
`M` over `U` by applying `α` to the pullback of `a`. -/
theorem homEquiv_val_app {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (α : (Scheme.Modules.pullback f).obj M ⟶ N) (U : X.Opens) (a : M.val.obj (op U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N) α).val.app (op U) a =
      α.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f M U (f ⁻¹ᵁ U) le_rfl a) := by
  rw [Adjunction.homEquiv_apply]
  unfold pullbackSection
  rw [show (homOfLE (le_refl (f ⁻¹ᵁ U))).op = 𝟙 _ from Subsingleton.elim _ _]
  simp
  rfl

/-- **Morphisms out of a pullback are determined on pulled-back sections.**  Two morphisms
`f^*M ⟶ N` that agree on `pullbackSection f M U (f⁻¹U) a` for every open `U` of the target and
every section `a` of `M` over `U` are equal. -/
theorem hom_ext_of_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    {α β : (Scheme.Modules.pullback f).obj M ⟶ N}
    (h : ∀ (U : X.Opens) (a : M.val.obj (op U)),
      α.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f M U (f ⁻¹ᵁ U) le_rfl a) =
        β.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f M U (f ⁻¹ᵁ U) le_rfl a)) :
    α = β := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).injective
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext a
  exact (homEquiv_val_app f α U a).trans ((h U a).trans (homEquiv_val_app f β U a).symm)

/-! ### The canonical identification on sections -/

/-- **The canonical identification on sections, at arbitrary opens.**  It carries the section
obtained by pulling `a` back along `g` and then along `q` to the section obtained by pulling `a`
back along the composite. -/
theorem canHom_val_app_pullbackSection {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X)
    (pi : W ⟶ X) (hpi : q ≫ g = pi) (F : X.Modules) (U : X.Opens) (W₀ : Z.Opens) (V : W.Opens)
    (hg : W₀ ≤ g ⁻¹ᵁ U) (hf : V ≤ q ⁻¹ᵁ W₀) (h : V ≤ pi ⁻¹ᵁ U) (a : F.val.obj (op U)) :
    (canHom q g pi hpi F).val.app (op V)
        (pullbackSection q ((Scheme.Modules.pullback g).obj F) W₀ V hf
          (pullbackSection g F U W₀ hg a))
      = pullbackSection pi F U V h a := by
  rw [canHom]
  change ((Scheme.Modules.pullbackCongr hpi).hom.app F).val.app (op V)
    (((Scheme.Modules.pullbackComp q g).hom.app F).val.app (op V) _) = _
  rw [pullbackSection_comp q g F U W₀ V hg hf (hpi ▸ h), pullbackSection_congr hpi F U V _ h]

/-- The inverse of the canonical identification carries a pulled-back section to the twice
pulled-back section. -/
theorem canHom_inv_val_app_pullbackSection {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X)
    (pi : W ⟶ X) (hpi : q ≫ g = pi) (F : X.Modules) (U : X.Opens) (W₀ : Z.Opens) (V : W.Opens)
    (hg : W₀ ≤ g ⁻¹ᵁ U) (hf : V ≤ q ⁻¹ᵁ W₀) (h : V ≤ pi ⁻¹ᵁ U) (a : F.val.obj (op U)) :
    (inv (canHom q g pi hpi F)).val.app (op V) (pullbackSection pi F U V h a)
      = pullbackSection q ((Scheme.Modules.pullback g).obj F) W₀ V hf
          (pullbackSection g F U W₀ hg a) := by
  exact inv_val_app_eq_of_val_app_eq _ V _ _
    (canHom_val_app_pullbackSection q g pi hpi F U W₀ V hg hf h a)

/-! ### Iterated pulled-back sections, and the criteria they support -/

/-- The section of `q^*(g^*F)` over `q⁻¹(g⁻¹U)` obtained by pulling a section of `F` over `U`
back along `g` and then along `q`. -/
noncomputable def doublePullbackSection {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X)
    (F : X.Modules) (U : X.Opens) (a : F.val.obj (op U)) :
    ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback g).obj F)).val.obj
      (op (q ⁻¹ᵁ (g ⁻¹ᵁ U))) :=
  pullbackSection q ((Scheme.Modules.pullback g).obj F) (g ⁻¹ᵁ U) (q ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
    (pullbackSection g F U (g ⁻¹ᵁ U) le_rfl a)

/-- **Morphisms out of a twice-iterated pullback are determined on twice pulled-back
sections.** -/
theorem hom_ext_of_doublePullbackSection {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X)
    {F : X.Modules} {N : W.Modules}
    {α β : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback g).obj F) ⟶ N}
    (h : ∀ (U : X.Opens) (a : F.val.obj (op U)),
      α.val.app (op (q ⁻¹ᵁ (g ⁻¹ᵁ U))) (doublePullbackSection q g F U a)
        = β.val.app (op (q ⁻¹ᵁ (g ⁻¹ᵁ U))) (doublePullbackSection q g F U a)) :
    α = β := by
  refine (cancel_epi (inv (canHom q g (q ≫ g) rfl F))).mp
    (hom_ext_of_pullbackSection (q ≫ g) (M := F) (N := N) ?_)
  intro U a
  have e := canHom_inv_val_app_pullbackSection q g (q ≫ g) rfl F U (g ⁻¹ᵁ U) ((q ≫ g) ⁻¹ᵁ U)
    le_rfl le_rfl le_rfl a
  exact (inv_comp_val_app_eq _ α _ _ _ e).trans
    ((h U a).trans (inv_comp_val_app_eq _ β _ _ _ e).symm)

end DCAG.AlgebraicGeometry.ModuleLimits

end
