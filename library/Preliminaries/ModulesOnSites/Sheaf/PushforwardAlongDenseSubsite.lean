/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/AffineSectionsFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.RealizationComparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-!
# Restriction of sheaves of modules to a dense subsite

Restriction of sheaves of modules along a dense subsite `v : C ⥤ C'` and an isomorphism `φ` from a
sheaf of rings on `C` to the restriction of a sheaf of rings on `C'` is fully faithful. The universe
of the modules is independent of that of the rings.

## Main results

* `DCAG.DenseSubsiteModules.faithful_pushforward`: the restriction is faithful, for every `φ`.
* `DCAG.DenseSubsiteModules.full_pushforward`: it is full if `φ` is an isomorphism.

## References

* [Stacks Project, Tag 06ZS](https://stacks.math.columbia.edu/tag/06ZS)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory Functor Opposite

universe u m u₁ v₁ u₂ v₂

namespace DCAG.DenseSubsiteModules

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- Restriction of sheaves of modules is restriction of the underlying sheaves of abelian groups. -/
lemma pushforward_comp_toSheaf :
    SheafOfModules.pushforward.{m} φ ⋙ SheafOfModules.toSheaf.{m} S =
      SheafOfModules.toSheaf.{m} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{m} J K := rfl

/-- Restriction of sheaves of modules along a dense subsite is faithful. -/
instance faithful_pushforward : (SheafOfModules.pushforward.{m} φ).Faithful := by
  have := IsDenseSubsite.isCoverDense J K v
  have := IsDenseSubsite.isLocallyFull J K v
  exact Faithful.of_comp_eq (pushforward_comp_toSheaf J K v φ)

/-- If `φ` is an isomorphism, then a morphism between restrictions is linear over the sections of
`R` on the objects of the subsite. -/
private lemma app_smul_of_isIso [IsIso φ] {M N : SheafOfModules.{m} R}
    (f : (SheafOfModules.pushforward.{m} φ).obj M ⟶ (SheafOfModules.pushforward.{m} φ).obj N)
    (Y : C) (r : R.obj.obj (op (v.obj Y))) (x : M.val.obj (op (v.obj Y))) :
    (show N.val.obj (op (v.obj Y)) from f.val.app (op Y) (r • x)) =
      r • (show N.val.obj (op (v.obj Y)) from f.val.app (op Y) x) := by
  have : IsIso φ.hom := (sheafToPresheaf J RingCat.{u}).map_isIso φ
  obtain ⟨s, rfl⟩ : ∃ s, φ.hom.app (op Y) s = r :=
    (ConcreteCategory.bijective_of_isIso (φ.hom.app (op Y))).2 r
  exact (f.val.app (op Y)).hom.map_smul s x

/-- Restriction of sheaves of modules along a dense subsite and an isomorphism of sheaves of rings
is full. -/
instance full_pushforward [IsIso φ] : (SheafOfModules.pushforward.{m} φ).Full where
  map_surjective {M N} f := by
    have := IsDenseSubsite.isCoverDense J K v
    have := IsDenseSubsite.isLocallyFull J K v
    obtain ⟨g, hg⟩ := (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).map_surjective
      (X := (SheafOfModules.toSheaf.{m} R).obj M) (Y := (SheafOfModules.toSheaf.{m} R).obj N)
      ((SheafOfModules.toSheaf.{m} S).map f)
    have key (Y : C) (x : M.val.obj (op (v.obj Y))) :
        g.hom.app (op (v.obj Y)) x = f.val.app (op Y) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hg) (op Y)) x
    refine ⟨⟨PresheafOfModules.homMk g.hom ?_⟩, ?_⟩
    · rintro ⟨X⟩ r y
      refine IsCoverDense.ext (K := K) v ((sheafCompose K (forget AddCommGrpCat.{m})).obj
        ((SheafOfModules.toSheaf.{m} R).obj N)) X fun {Y} hY ↦ ?_
      have nat (x : M.val.obj (op X)) : N.val.map hY.op (g.hom.app (op X) x) =
          g.hom.app (op (v.obj Y)) (M.val.map hY.op x) :=
        (ConcreteCategory.congr_hom (g.hom.naturality hY.op) x).symm
      refine (nat (r • y)).trans (.trans ?_ (N.val.map_smul hY.op r (g.hom.app (op X) y)).symm)
      rw [M.val.map_smul]
      exact (key Y _).trans ((app_smul_of_isIso J K v φ f Y _ _).trans
        (congrArg _ ((key Y _).symm.trans (nat y).symm)))
    · exact _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Y ↦
        ModuleCat.hom_ext (LinearMap.ext (key Y.unop)))

end DCAG.DenseSubsiteModules

end
