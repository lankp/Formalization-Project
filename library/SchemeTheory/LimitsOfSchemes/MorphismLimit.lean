/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/MorphismLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse

/-!
# Descent of morphisms of finitely presented modules through a limit of affine schemes

Two morphisms of sheaves of modules of finite presentation on a stage of a cofiltered diagram of
affine schemes which agree on the limit agree on a later stage.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isAffine`: the affine case of
  [Stacks, Tag 01ZR] (3).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules DCAG.AlgebraicGeometry.AffineTilde

/-- On an affine morphism of affine schemes, the pullbacks of two morphisms of sheaves associated
with modules agree if and only if the base changes of the morphisms of modules do. -/
private theorem pullback_map_tildeOf_eq_iff {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    {M N : ModuleCat.{u} Γ(Y, ⊤)} (v w : M ⟶ N) :
    (Scheme.Modules.pullback f).map ((tildeOf Y).map v) =
        (Scheme.Modules.pullback f).map ((tildeOf Y).map w) ↔
      (ModuleCat.extendScalars (Scheme.Hom.appTop f).hom).map v =
        (ModuleCat.extendScalars (Scheme.Hom.appTop f).hom).map w := by
  let Θ := tildeOfPullbackIso f
  have nat (v : M ⟶ N) : (Scheme.Modules.pullback f).map ((tildeOf Y).map v) ≫ Θ.hom.app N =
      Θ.hom.app M ≫ (tildeOf X).map
        ((ModuleCat.extendScalars (Scheme.Hom.appTop f).hom).map v) := Θ.hom.naturality v
  rw [← cancel_mono (Θ.hom.app N), nat v, nat w, cancel_epi, (tildeOf X).map_injective.eq_iff]

/-- Let `R` be the filtered colimit of `A`-algebras `B_l`. Two linear maps from a finite `A`-module
that agree after base change to `R` agree after base change to some `B_l`. -/
private theorem exists_extendScalars_map_eq {K : Type u} [Category.{u} K] [IsFiltered K]
    {A : CommRingCat.{u}} {E : K ⥤ CommRingCat.{u}} {d : Cocone E} (hd : IsColimit d)
    (α : ∀ l, A ⟶ E.obj l) (hα : ∀ {l m : K} (e : l ⟶ m), α l ≫ E.map e = α m) (β : A ⟶ d.pt)
    (hβ : ∀ l, α l ≫ d.ι.app l = β) (M N : ModuleCat.{u} A) [Module.Finite A M] (v w : M ⟶ N)
    (h : (ModuleCat.extendScalars β.hom).map v = (ModuleCat.extendScalars β.hom).map w) :
    ∃ l, (ModuleCat.extendScalars (α l).hom).map v = (ModuleCat.extendScalars (α l).hom).map w := by
  let _ (l : K) : Algebra A (E.obj l) := (α l).hom.toAlgebra
  let _ : Algebra A d.pt := β.hom.toAlgebra
  have ha {l m : K} (e : l ⟶ m) (x : A) :
      E.map e (algebraMap A (E.obj l) x) = algebraMap A (E.obj m) x :=
    congrArg (fun k ↦ (ConcreteCategory.hom k) x) (hα e)
  have haR (l : K) (x : A) : d.ι.app l (algebraMap A (E.obj l) x) = algebraMap A d.pt x :=
    congrArg (fun k ↦ (ConcreteCategory.hom k) x) (hβ l)
  have hbc : LinearMap.baseChange d.pt v.hom = LinearMap.baseChange d.pt w.hom :=
    ModuleCat.hom_ext_iff.mp h
  obtain ⟨l, hl⟩ :=
    DCAG.RingFilteredColimits.exists_baseChange_eq haR ha hd M N v.hom w.hom hbc
  exact ⟨l, ModuleCat.hom_ext hl⟩

section Affine

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]

include hc in
/-- Two morphisms of sheaves of modules of finite presentation on a stage of a cofiltered diagram of
affine schemes whose pullbacks to the limit agree have equal pullbacks to a later stage. -/
theorem exists_pullback_map_eq_of_isAffine (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (ψ₁ ψ₂ : F ⟶ G)
    (h : (Scheme.Modules.pullback (c.π.app i)).map ψ₁ =
      (Scheme.Modules.pullback (c.π.app i)).map ψ₂) :
    ∃ (j : I) (e : j ⟶ i),
      (Scheme.Modules.pullback (D.map e)).map ψ₁ =
        (Scheme.Modules.pullback (D.map e)).map ψ₂ := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  obtain ⟨M, _, ⟨eF⟩⟩ := exists_iso_tildeOf (D.obj i) F
  obtain ⟨N, _, ⟨eG⟩⟩ := exists_iso_tildeOf (D.obj i) G
  let T := tildeOf (D.obj i)
  have hT (ψ : F ⟶ G) : ψ = eF.inv ≫ T.map (T.preimage (eF.hom ≫ ψ ≫ eG.inv)) ≫ eG.hom := by
    rw [T.map_preimage]
    simp
  have hd : IsColimit (Scheme.Γ.mapCocone (c.whisker (Over.forget i)).op) :=
    have (k : (Over i)ᵒᵖ) : IsAffine ((Over.forget i ⋙ D).op.obj k).unop :=
      inferInstanceAs (IsAffine (D.obj k.unop.left))
    isColimitOfPreserves Scheme.Γ
      ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc).op
  let p (j : I) : c.pt ⟶ D.obj j := c.π.app j
  obtain ⟨l, hl⟩ := exists_extendScalars_map_eq hd (fun l ↦ (D.map l.unop.hom).appTop)
    (fun {l m} e ↦ (Scheme.Hom.comp_appTop (D.map e.unop.left) (D.map l.unop.hom)).symm.trans
      (by rw [← D.map_comp, Over.w e.unop]))
    (p i).appTop
    (fun l ↦ (Scheme.Hom.comp_appTop (p l.unop.left) (D.map l.unop.hom)).symm.trans
      (congrArg Scheme.Hom.appTop (c.w l.unop.hom)))
    M N (T.preimage (eF.hom ≫ ψ₁ ≫ eG.inv)) (T.preimage (eF.hom ≫ ψ₂ ≫ eG.inv))
    ((pullback_map_tildeOf_eq_iff (p i) _ _).mp (by
      change (Scheme.Modules.pullback (p i)).map (T.map _) =
        (Scheme.Modules.pullback (p i)).map (T.map _)
      rw [T.map_preimage, T.map_preimage]
      simp only [Functor.map_comp]
      exact congrArg (fun x ↦ _ ≫ x ≫ _) h))
  refine ⟨l.unop.left, l.unop.hom, ?_⟩
  rw [hT ψ₁, hT ψ₂]
  simp only [Functor.map_comp]
  exact congrArg (fun x ↦ _ ≫ x ≫ _) ((pullback_map_tildeOf_eq_iff (D.map l.unop.hom) _ _).mpr hl)

end Affine

section IndexHomUniverse

open CategoryTheory.Functor CategoryTheory.Functor.FullImage

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ i, IsAffine (D.obj i)]

include c in
/-- `exists_pullback_map_eq_of_isAffine` for an index category with morphisms in any universe. -/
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
      (fun j ↦ inferInstanceAs (IsAffine (D.obj j.as))) ⟨i⟩ F G ‹_› ‹_› ψ₁ ψ₂ h
  refine ⟨j.as, hom D gm, ?_⟩
  rw [map_hom D gm]
  exact hj

end IndexHomUniverse

end DCAG.AlgebraicGeometry.ModuleLimits
