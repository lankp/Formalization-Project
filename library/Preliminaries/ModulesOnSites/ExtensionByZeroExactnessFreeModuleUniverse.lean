/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactnessFreeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.ExtensionByZero
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Exactness of extension by zero for modules in a larger universe

Let `(C, J)` be a site, `R` a sheaf of rings on it and `U` an object of `C`. Extension by zero
`j_{U!}` from `C/U` is exact and reflects exactness. The universes of the objects, the morphisms and
the ring are independent; that of the modules is `max v a`, since the sections of `j_{U!} M` over
`V` are a direct sum over the morphisms `V ⟶ U`.

## Main results

* `DCAG.Sites.ExtensionByZero.FreeModuleUniverse.unit_mono`: the unit of `j_{U!} ⊣ j_U^*` is a
  monomorphism.
* `DCAG.Sites.ExtensionByZero.FreeModuleUniverse.extensionByZero_exact`: `j_{U!}` is exact.
* `DCAG.Sites.ExtensionByZero.FreeModuleUniverse.extensionByZero_exact_iff`: `j_{U!}` preserves and
  reflects exactness.

## Implementation notes

Lean does not solve `max v ?a = m` for a compound universe `m`, so a use of these statements names
the universes: those of the modules, the ring, the morphisms and the objects, in this order.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 0E8G](https://stacks.math.columbia.edu/tag/0E8G)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.FreeModuleUniverse

universe a w v u

section Presheaf

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{v, a}]

/-- The direct sum model of extension by zero of presheaves of modules is faithful. -/
lemma presheafExtension_faithful :
    (DCAG.Sites.OverModules.extensionFunctor.{v, u, w, a} O U).Faithful where
  map_injective {M M'} {f g} h := by
    refine PresheafOfModules.hom_ext fun A => ?_
    have h₁ := congrArg (fun α => PresheafOfModules.Hom.app α (op A.unop.left)) h
    simp only [DCAG.Sites.OverModules.extensionFunctor_map_app_eq] at h₁
    have h₂ := Sigma.ι (DCAG.Sites.OverModules.extensionSummands O U M (op A.unop.left))
      A.unop.hom ≫= h₁
    simp only [Sigma.ι_map] at h₂
    exact (cancel_mono _).1 h₂

/-- The pullback of presheaves of modules along `Over.forget U` is the direct sum model of extension
by zero. -/
noncomputable def presheafPullbackIsoExtension :
    PresheafOfModules.pullback.{a} (F := Over.forget U)
        (R := O) (S := (Over.forget U).op ⋙ O) (𝟙 ((Over.forget U).op ⋙ O)) ≅
      DCAG.Sites.OverModules.extensionFunctor.{v, u, w, a} O U :=
  Adjunction.leftAdjointUniq
    (PresheafOfModules.pullbackPushforwardAdjunction.{a} (F := Over.forget U)
      (R := O) (S := (Over.forget U).op ⋙ O) (𝟙 ((Over.forget U).op ⋙ O)))
    (DCAG.Sites.OverModules.extensionFunctorAdjunction.{v, u, w, a} O U)

/-- The pullback of presheaves of modules along `Over.forget U` is faithful. -/
lemma presheafPullback_faithful :
    (PresheafOfModules.pullback.{a} (F := Over.forget U)
      (R := O) (S := (Over.forget U).op ⋙ O)
      (𝟙 ((Over.forget U).op ⋙ O))).Faithful :=
  have : (DCAG.Sites.OverModules.extensionFunctor.{v, u, w, a} O U).Faithful :=
    presheafExtension_faithful O U
  Functor.Faithful.of_iso (presheafPullbackIsoExtension O U).symm

end Presheaf

section Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{w}) (U : C)
  [HasSheafify J AddCommGrpCat.{max v a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}]

/-- Restriction of presheaves of modules over the underlying presheaf of `R` is a right adjoint. -/
local instance presheafRestrictionIsRightAdjoint' :
    (PresheafOfModules.pushforward.{max v a} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).IsRightAdjoint :=
  SheafOfModules.presheafOverRestriction_of_univLE R U

omit [HasSheafify J AddCommGrpCat.{max v a}] [J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- The pullback of presheaves of modules over the underlying presheaf of `R` is faithful. -/
@[sga "4 IV 11.3.1" "special case"]
private lemma presheafPullbackSheaf_faithful :
    (PresheafOfModules.pullback.{max v a} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).Faithful :=
  presheafPullback_faithful R.obj U

omit [HasSheafify J AddCommGrpCat.{max v a}] [J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- The unit of the adjunction for presheaves of modules is a monomorphism. -/
private lemma presheafUnit_mono (G : SheafOfModules.{max v a} (R.over U)) :
    Mono ((PresheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).unit.app G.val) :=
  have : (PresheafOfModules.pullback.{max v a} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).Faithful :=
    presheafPullbackSheaf_faithful J R U
  Adjunction.unit_mono_of_L_faithful _ G.val

omit [HasSheafify J AddCommGrpCat.{max v a}] [J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- The unit of the adjunction for presheaves of modules is locally injective. -/
private lemma presheafUnit_isLocallyInjective (G : SheafOfModules.{max v a} (R.over U)) :
    Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map
        ((PresheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
          (R := R.obj) (S := (R.over U).obj)
          (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).unit.app G.val)) := by
  have := presheafUnit_mono J R U G
  have hm := Functor.map_mono (PresheafOfModules.toPresheaf (R.over U).obj)
    ((PresheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).unit.app G.val)
  exact Presheaf.isLocallyInjective_of_injective _ _ fun X =>
    (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm X)

omit [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- The restriction to the slice of the unit of the sheafification is locally injective. -/
private lemma pushforward_sheafificationUnit_isLocallyInjective
    (P : PresheafOfModules.{max v a} R.obj) :
    Presheaf.IsLocallyInjective (J.over U) ((PresheafOfModules.toPresheaf (R.over U).obj).map
      ((PresheafOfModules.pushforward.{max v a} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).map
          ((PresheafOfModules.sheafificationAdjunction.{max v a} (𝟙 R.obj)).unit.app P))) := by
  have hs : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map
      ((PresheafOfModules.sheafificationAdjunction.{max v a} (𝟙 R.obj)).unit.app P)) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (J.W_toSheafify P.presheaf).isLocallyInjective
  exact Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U)
    ((PresheafOfModules.toPresheaf R.obj).map
      ((PresheafOfModules.sheafificationAdjunction.{max v a} (𝟙 R.obj)).unit.app P))

omit [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- The unit of the adjunction `j_{U!} ⊣ j_U^*` for sheaves of modules is a monomorphism. -/
theorem unit_mono (G : SheafOfModules.{max v a} (R.over U)) :
    Mono ((SheafOfModules.PullbackConstruction.adjunction.{max v a}
      (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)).unit.app G) := by
  let pAdj := PresheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
    (R := R.obj) (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom
  let P := (PresheafOfModules.pullback.{max v a} (F := Over.forget U) (R := R.obj)
    (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom).obj G.val
  let sAdj := PresheafOfModules.sheafificationAdjunction.{max v a} (𝟙 R.obj)
  let A := SheafOfModules.PullbackConstruction.adjunction.{max v a}
    (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)
  let push := PresheafOfModules.pushforward.{max v a} (F := Over.forget U) (R := R.obj)
    (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom
  have hform : (SheafOfModules.forget (R.over U)).map (A.unit.app G) =
      pAdj.unit.app G.val ≫ push.map (sAdj.unit.app P) := rfl
  have hp := presheafUnit_isLocallyInjective J R U G
  have hs := pushforward_sheafificationUnit_isLocallyInjective J R U P
  have : Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf (R.over U)).map (A.unit.app G)) := by
    change Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map
        ((SheafOfModules.forget (R.over U)).map (A.unit.app G)))
    rw [hform]
    exact (congrArg (Presheaf.IsLocallyInjective (J.over U)) (Functor.map_comp _
      (pAdj.unit.app G.val) (push.map (sAdj.unit.app P)))).mpr inferInstance
  exact (SheafOfModules.toSheaf (R.over U)).mono_of_mono_map (Sheaf.mono_of_isLocallyInjective _)

omit [HasSheafify (J.over U) AddCommGrpCat.{max v a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}] in
/-- Extension by zero preserves monomorphisms. -/
@[sga "4 IV 11.3.1" "Exactness clause", sga "4 XVII 5.1.1" "module version"]
lemma extensionByZero_preservesMonomorphisms :
    Functor.PreservesMonomorphisms (SheafOfModules.pullback.{max v a}
      (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)) := by
  have hP : Functor.PreservesMonomorphisms
      (PresheafOfModules.pullback.{max v a} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom) :=
    (Functor.PreservesMonomorphisms.iso_iff
      (presheafPullbackIsoExtension R.obj U)).2
      (DCAG.Sites.OverModules.extensionFunctor_preservesMonos R.obj U)
  refine (Functor.PreservesMonomorphisms.iso_iff
    (SheafOfModules.pullbackIso.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U))).2 ?_
  infer_instance

/-- Extension by zero of sheaves of modules from `C/U` to `C` is exact. -/
theorem extensionByZero_exact :
    exactFunctor (SheafOfModules.{max v a} (R.over U)) (SheafOfModules.{max v a} R)
      (SheafOfModules.pullback.{max v a}
        (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)) := by
  have hadd₀ : (SheafOfModules.pushforward.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U)).Additive :=
    ⟨by intros; ext; rfl⟩
  have hadd : (SheafOfModules.pullback.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U)).Additive :=
    (SheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U)).left_adjoint_additive
  have hmono : Functor.PreservesMonomorphisms (SheafOfModules.pullback.{max v a}
      (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)) :=
    extensionByZero_preservesMonomorphisms J R U
  have hcol : PreservesColimitsOfSize.{0, 0} (SheafOfModules.pullback.{max v a}
      (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)) :=
    (SheafOfModules.pullbackPushforwardAdjunction.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U)).leftAdjoint_preservesColimits
  have hhom : Functor.PreservesHomology (SheafOfModules.pullback.{max v a}
      (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)) :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact (exactFunctor_iff _).2 ⟨Functor.preservesFiniteLimits_of_preservesHomology _,
    PreservesColimitsOfSize.preservesFiniteColimits _⟩

/-- A short complex of sheaves of modules on `C/U` is exact if and only if its extension by zero is.
-/
@[stacks 0E8G "for independent universes"]
theorem extensionByZero_exact_iff
    (S : ShortComplex (SheafOfModules.{max v a} (R.over U))) :
    (S.map (SheafOfModules.pullback.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U))).Exact ↔ S.Exact := by
  let F := SheafOfModules.pullback.{max v a} (F := Over.forget U)
    (𝟙 (R.over U) : R.over U ⟶ R.over U)
  let A := SheafOfModules.PullbackConstruction.adjunction.{max v a}
    (F := Over.forget U) (𝟙 (R.over U) : R.over U ⟶ R.over U)
  have : ∀ X : SheafOfModules.{max v a} (R.over U), Mono (A.unit.app X) := unit_mono J R U
  have : (SheafOfModules.forget (R.over U) ⋙
      PresheafOfModules.pullback.{max v a} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : R.over U ⟶ R.over U).hom ⋙
      PresheafOfModules.sheafification.{max v a} (R₀ := R.obj) (𝟙 R.obj)).Faithful :=
    A.faithful_L_of_mono_unit_app
  have : F.Faithful := Functor.Faithful.of_iso
    (SheafOfModules.pullbackIso.{max v a} (F := Over.forget U)
      (𝟙 (R.over U) : R.over U ⟶ R.over U)).symm
  obtain ⟨_, _⟩ := (exactFunctor_iff F).mp (extensionByZero_exact J R U)
  simpa only [F] using ShortComplex.exact_map_iff_of_faithful S F

end Sheaf

end DCAG.Sites.ExtensionByZero.FreeModuleUniverse

end
