/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/MorphismLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent

/-!
# Descent of morphisms of finitely presented modules through a limit of affine schemes

Let `D` be a cofiltered diagram of affine schemes with limit cone `c`, and let `F`, `G` be sheaves
of modules of finite presentation on a stage `D.obj i`. This file proves the affine case of
[Stacks Project, Tag 01ZR] (2) and (3): a morphism between the pullbacks of `F` and `G` to the
limit is, up to isomorphisms of its source and target, the pullback of a morphism at a later
stage, and two morphisms `F ⟶ G` whose pullbacks to the limit agree already have equal pullbacks
to a later stage.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isAffine`: Tag 01ZR (3) for a
  cofiltered diagram of affine schemes.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_of_isAffine'`,
  `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isAffine'`: the same two
  statements for an index category whose morphisms lie in an arbitrary universe.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 05N7](https://stacks.math.columbia.edu/tag/05N7)
* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules DCAG.AlgebraicGeometry.AffineTilde DCAG.ModuleCat

section Affine

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]

include hc in
/-- **Stacks Project, Tag 01ZR (3)** for a cofiltered diagram of affine schemes: two morphisms of
sheaves of modules of finite presentation on a stage whose pullbacks to the limit agree already
have equal pullbacks to a later stage. -/
theorem exists_pullback_map_eq_of_isAffine (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (ψ₁ ψ₂ : F ⟶ G)
    (h : (Scheme.Modules.pullback (c.π.app i)).map ψ₁ =
      (Scheme.Modules.pullback (c.π.app i)).map ψ₂) :
    ∃ (j : I) (e : j ⟶ i),
      (Scheme.Modules.pullback (D.map e)).map ψ₁ =
        (Scheme.Modules.pullback (D.map e)).map ψ₂ := by
  classical
  obtain ⟨M, hM, ⟨eF⟩⟩ := exists_iso_tildeOf (D.obj i) F
  obtain ⟨N, hN, ⟨eG⟩⟩ := exists_iso_tildeOf (D.obj i) G
  set T := tildeOf (D.obj i)
  set v₁ : M ⟶ N := T.preimage (eF.hom ≫ ψ₁ ≫ eG.inv)
  set v₂ : M ⟶ N := T.preimage (eF.hom ≫ ψ₂ ≫ eG.inv)
  have hTv₁ : T.map v₁ = eF.hom ≫ ψ₁ ≫ eG.inv := T.map_preimage _
  have hTv₂ : T.map v₂ = eF.hom ≫ ψ₂ ≫ eG.inv := T.map_preimage _
  have key : (Scheme.Modules.pullback (c.π.app i)).map (T.map v₁) =
      (Scheme.Modules.pullback (c.π.app i)).map (T.map v₂) := by
    rw [hTv₁, hTv₂]; simp only [Functor.map_comp, h]
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  set Θ := tildeOfPullbackIso (X := c.pt) (Y := D.obj i) (c.π.app i)
  have nat : ∀ v : M ⟶ N, (Scheme.Modules.pullback (c.π.app i)).map (T.map v) ≫ Θ.hom.app N
      = Θ.hom.app M ≫ (tildeOf c.pt).map
        ((ModuleCat.extendScalars (Scheme.Hom.appTop (c.π.app i)).hom).map v) :=
    fun v => Θ.hom.naturality v
  have key2 : (ModuleCat.extendScalars (Scheme.Hom.appTop (c.π.app i)).hom).map v₁ =
      (ModuleCat.extendScalars (Scheme.Hom.appTop (c.π.app i)).hom).map v₂ := by
    apply (tildeOf c.pt).map_injective
    rw [← cancel_epi (Θ.hom.app M), ← nat v₁, ← nat v₂, key]
  set E : (Over i)ᵒᵖ ⥤ CommRingCat.{u} := (Over.forget i ⋙ D).op ⋙ Scheme.Γ
  set d : Cocone E := Scheme.Γ.mapCocone (c.whisker (Over.forget i)).op
  have hd : IsColimit d := by
    have hl : IsLimit (c.whisker (Over.forget i)) :=
      (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
    have : ∀ j : (Over i)ᵒᵖ, IsAffine ((Over.forget i ⋙ D).op.obj j).unop := by
      intro j; dsimp; infer_instance
    exact isColimitOfPreserves Scheme.Γ hl.op
  let _ : ∀ l : (Over i)ᵒᵖ, Algebra Γ(D.obj i, ⊤) (E.obj l) :=
    fun l => ((D.map l.unop.hom).appTop).hom.toAlgebra
  let _ : Algebra Γ(D.obj i, ⊤) d.pt := ((c.π.app i).appTop).hom.toAlgebra
  have ha : ∀ {l m : (Over i)ᵒᵖ} (e : l ⟶ m) (x : Γ(D.obj i, ⊤)),
      E.map e (algebraMap Γ(D.obj i, ⊤) (E.obj l) x) = algebraMap Γ(D.obj i, ⊤) (E.obj m) x := by
    intro l m e x
    change (D.map e.unop.left).appTop ((D.map l.unop.hom).appTop x) = (D.map m.unop.hom).appTop x
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← D.map_comp, Over.w e.unop]
  have haR : ∀ (l : (Over i)ᵒᵖ) (x : Γ(D.obj i, ⊤)),
      d.ι.app l (algebraMap Γ(D.obj i, ⊤) (E.obj l) x) = algebraMap Γ(D.obj i, ⊤) d.pt x := by
    intro l x
    change (c.π.app l.unop.left).appTop ((D.map l.unop.hom).appTop x) = (c.π.app i).appTop x
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, c.w l.unop.hom]
  have hfin : Module.Finite Γ(D.obj i, ⊤) M := by have := hM; infer_instance
  have hbc : LinearMap.baseChange d.pt v₁.hom = LinearMap.baseChange d.pt v₂.hom :=
    ModuleCat.hom_ext_iff.mp key2
  obtain ⟨l, hl⟩ :=
    DCAG.RingFilteredColimits.exists_baseChange_eq haR ha hd M N v₁.hom v₂.hom hbc
  refine ⟨l.unop.left, l.unop.hom, ?_⟩
  have step : (Scheme.Modules.pullback (D.map l.unop.hom)).map (T.map v₁) =
      (Scheme.Modules.pullback (D.map l.unop.hom)).map (T.map v₂) := by
    set Θ' := tildeOfPullbackIso (X := D.obj l.unop.left) (Y := D.obj i) (D.map l.unop.hom)
    have nat' : ∀ v : M ⟶ N,
        (Scheme.Modules.pullback (D.map l.unop.hom)).map (T.map v) ≫ Θ'.hom.app N
          = Θ'.hom.app M ≫ (tildeOf (D.obj l.unop.left)).map
            ((ModuleCat.extendScalars (Scheme.Hom.appTop (D.map l.unop.hom)).hom).map v) :=
      fun v => Θ'.hom.naturality v
    rw [← cancel_mono (Θ'.hom.app N), nat' v₁, nat' v₂]
    congr 2
    exact ModuleCat.hom_ext hl
  rw [hTv₁, hTv₂] at step
  simp only [Functor.map_comp] at step
  rw [← cancel_epi ((Scheme.Modules.pullback (D.map l.unop.hom)).map eF.hom),
    ← cancel_mono ((Scheme.Modules.pullback (D.map l.unop.hom)).map eG.inv)]
  simpa using step

end Affine

/-! ### Index categories with morphisms in an arbitrary universe -/

section IndexHomUniverse

open CategoryTheory.Functor CategoryTheory.Functor.FullImage

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ i, IsAffine (D.obj i)]

include c in
/-- **Stacks Project, Tag 01ZR (3)** for a cofiltered diagram of affine schemes, with the index
morphism universe unrestricted: the statement of `exists_pullback_map_eq_of_isAffine` for an index
category `[Category.{v} I]`. -/
theorem exists_pullback_map_eq_of_isAffine' (hc : IsLimit c) (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (ψ₁ ψ₂ : F ⟶ G)
    (h : (Scheme.Modules.pullback (c.π.app i)).map ψ₁ =
      (Scheme.Modules.pullback (c.π.app i)).map ψ₂) :
    ∃ (j : I) (e : j ⟶ i),
      (Scheme.Modules.pullback (D.map e)).map ψ₁ =
        (Scheme.Modules.pullback (D.map e)).map ψ₂ := by
  obtain ⟨j, gm, hj⟩ :=
    @exists_pullback_map_eq_of_isAffine (FullImage D) _ _ (ι D) (cone D c) (isLimitCone D hc)
      (fun j => inferInstanceAs (IsAffine (D.obj j.as))) ⟨i⟩ F G ‹_› ‹_› ψ₁ ψ₂ h
  refine ⟨j.as, hom D gm, ?_⟩
  rw [map_hom D gm]
  exact hj

end IndexHomUniverse

end DCAG.AlgebraicGeometry.ModuleLimits

end
