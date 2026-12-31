/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentDenseSubsiteReflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardAlongDenseSubsite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite

/-!
# Quasi-coherence and restriction to a dense subsite

Let `i : C ⥤ D` be the inclusion of a dense subsite and `R` a sheaf of rings on `D`. Restriction
along `i` is an equivalence from the sheaves of `R`-modules to those of modules over the restriction
of `R`, and a sheaf of `R`-modules is quasi-coherent if and only if its restriction is.

## Main definitions

* `DCAG.DenseSubsiteModules.moduleRestrictionEquivalenceOfUniv`: the equivalence, the universe of
  the modules being independent of that of `R`.

## Main results

* `DCAG.SheafOfModules.hasGlobalPresentation_of_subsiteRestriction`: a sheaf of modules has a global
  presentation if its restriction has one.
* `DCAG.SheafOfModules.isQuasicoherentOnSite_subsiteRestriction_iff`.

## Implementation notes

A global presentation of a module lives in a larger universe over the same sheaf of rings, so the
equivalence is needed in two universes; `DCAG.DenseSubsiteModules.moduleRestrictionEquivalence` has
one.

## References

* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
* [Stacks Project, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe r w m u v

namespace DCAG.DenseSubsiteModules

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  (i : C ⥤ D) [i.Full] [i.Faithful] [i.IsDenseSubsite J K] (R : Sheaf K RingCat.{r})

/-- Restriction of sheaves of modules along the inclusion of a dense subsite, in any universe of
modules. An abbreviation, so that the lemmas on `SheafOfModules.pushforward` apply. -/
abbrev moduleRestrictionOfUniv :
    _root_.SheafOfModules.{m} R ⥤ _root_.SheafOfModules.{m} (ringRestriction J K i R) :=
  _root_.SheafOfModules.pushforward.{m} (𝟙 (ringRestriction J K i R))

/-- Restriction to a dense subsite is essentially surjective: a sheaf of modules is the restriction
of its direct image, which is a fully faithful functor. -/
instance essSurj_moduleRestrictionOfUniv :
    (moduleRestrictionOfUniv.{r, max u v w} J i R).EssSurj where
  mem_essImage N :=
    have : IsIso (_root_.SheafOfModules.pushforwardDirectImageAdjunction.{r, w}
        i J K R).counit := Adjunction.counit_isIso_of_R_fully_faithful _
    ⟨(_root_.SheafOfModules.directImage.{r, w} i J K R).obj N,
      ⟨asIso ((_root_.SheafOfModules.pushforwardDirectImageAdjunction.{r, w}
        i J K R).counit.app N)⟩⟩

/-- Restriction to a dense subsite is an equivalence. -/
instance isEquivalence_moduleRestrictionOfUniv :
    (moduleRestrictionOfUniv.{r, max u v w} J i R).IsEquivalence where

/-- Restriction along the inclusion of a dense subsite is an
equivalence from sheaves of `R`-modules to sheaves of modules over the restriction of `R`. -/
def moduleRestrictionEquivalenceOfUniv :
    _root_.SheafOfModules.{max u v w} R ≌
      _root_.SheafOfModules.{max u v w} (ringRestriction J K i R) :=
  (moduleRestrictionOfUniv.{r, max u v w} J i R).asEquivalence

/-- The inverse of `DCAG.DenseSubsiteModules.moduleRestrictionEquivalenceOfUniv` is additive. -/
instance additive_moduleRestrictionEquivalenceOfUniv_inverse :
    (moduleRestrictionEquivalenceOfUniv.{r, w} J i R).inverse.Additive :=
  have : (moduleRestrictionEquivalenceOfUniv.{r, w} J i R).functor.Additive :=
    inferInstanceAs (moduleRestrictionOfUniv.{r, max u v w} J i R).Additive
  Equivalence.inverse_additive _

end DCAG.DenseSubsiteModules

namespace DCAG.SheafOfModules

open DCAG.DenseSubsiteModules

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  (i : C ⥤ D) [i.Full] [i.Faithful] [i.IsDenseSubsite J K] (R : Sheaf K RingCat.{r})

/-- The restriction of `R`, as a module over itself, is the restriction of the sheaf of rings `R` as
a module over itself. -/
def subsiteRestrictionUnitIso :
    (moduleRestrictionOfUniv.{r, r} J i R).obj (_root_.SheafOfModules.unit R) ≅
      _root_.SheafOfModules.unit (ringRestriction J K i R) :=
  have := SheafOfModules.isIso_unitToPushforwardObjUnit (𝟙 (ringRestriction J K i R))
  (asIso (_root_.SheafOfModules.unitToPushforwardObjUnit
    (𝟙 (ringRestriction J K i R)))).symm

/-- A sheaf of modules has a global presentation if its restriction to a dense subsite has one. -/
theorem hasGlobalPresentation_of_subsiteRestriction
    (M : _root_.SheafOfModules.{max u v m} R)
    (h : ((moduleRestrictionOfUniv.{r, max u v m} J i R).obj M).HasGlobalPresentation) :
    M.HasGlobalPresentation := by
  have : PreservesColimitsOfSize.{max u v r m, max u v r m}
      (moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).inverse := inferInstance
  have : (moduleRestrictionEquivalenceOfUniv.{r, max r m} J i
      R).inverse.PreservesZeroMorphisms := inferInstance
  have k₁ : (moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).functor.obj
        (_root_.SheafOfModules.uliftForPresentation.{u, v, r, r, max u v m}
          (_root_.SheafOfModules.unit R)) ≅
      _root_.SheafOfModules.uliftForPresentation.{u, v, r, r, max u v m}
        (_root_.SheafOfModules.unit (ringRestriction J K i R)) :=
    (pushforwardUliftForPresentationIso.{u, v, r, r, max u v m} (𝟙 _)
      (_root_.SheafOfModules.unit R)).trans
      (_root_.SheafOfModules.uliftForPresentationMapIso.{u, v, r, r, max u v m}
        (subsiteRestrictionUnitIso J i R))
  have kM : (moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).functor.obj
        (_root_.SheafOfModules.uliftForPresentation.{u, v, r, max u v m, max u v r} M) ≅
      _root_.SheafOfModules.uliftForPresentation.{u, v, r, max u v m, max u v r}
        ((moduleRestrictionEquivalenceOfUniv.{r, m} J i R).functor.obj M) :=
    pushforwardUliftForPresentationIso.{u, v, r, max u v m, max u v r} (𝟙 _) M
  refine _root_.SheafOfModules.HasGlobalPresentation.of_iso
    ((moduleRestrictionEquivalenceOfUniv.{r, m} J i R).unitIso.app M).symm
    (hasGlobalPresentation_map
      ((moduleRestrictionEquivalenceOfUniv.{r, m} J i R).functor.obj M)
      (F₀ := (moduleRestrictionEquivalenceOfUniv.{r, m} J i R).inverse)
      (F := (moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).inverse)
      ((moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).inverse.mapIso k₁.symm ≪≫
        ((moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).unitIso.app _).symm)
      ((moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).inverse.mapIso kM.symm ≪≫
        ((moduleRestrictionEquivalenceOfUniv.{r, max r m} J i R).unitIso.app _).symm ≪≫
        _root_.SheafOfModules.uliftForPresentationMapIso.{u, v, r, max u v m, max u v r}
          ((moduleRestrictionEquivalenceOfUniv.{r, m} J i R).unitIso.app M)) h)

omit [i.Full] [i.Faithful] in
/-- A family of objects of a dense subsite that covers the final object covers it in the ambient
site. -/
theorem coversTop_obj_of_coversTop {I : Type*} {W : I → C} (hW : J.CoversTop W) :
    K.CoversTop (fun k ↦ i.obj (W k)) := by
  have : i.IsCoverDense K := Functor.IsDenseSubsite.isCoverDense J K i
  have himg : ∀ W₀ : C,
      Sieve.ofObjects (fun k ↦ i.obj (W k)) (i.obj W₀) ∈ K (i.obj W₀) := by
    intro W₀
    refine K.superset_covering ?_ ((i.functorPushforward_mem_iff J K).mpr (hW W₀))
    rintro Z g ⟨W₁, a, b, ha, rfl⟩
    obtain ⟨k, ⟨t⟩⟩ := (Sieve.mem_ofObjects_iff W a).mp ha
    exact (Sieve.mem_ofObjects_iff _ _).mpr ⟨k, ⟨b ≫ i.map t⟩⟩
  intro X
  refine K.transitive (i.is_cover_of_isCoverDense K X) _ ?_
  rintro Y g ⟨⟨W₀, l, b, fac⟩⟩
  exact K.pullback_stable l (himg W₀)

/-- A sheaf of modules is quasi-coherent if its restriction to a dense subsite is. -/
theorem isQuasicoherentOnSite_of_subsiteRestriction
    (M : _root_.SheafOfModules.{max u v m} R)
    (h : ((moduleRestrictionOfUniv.{r, max u v m} J i R).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite := by
  obtain ⟨I, W, hW, hpres⟩ :=
    (isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation _).mp h
  refine isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation M
    (coversTop_obj_of_coversTop J i hW) fun k ↦ ?_
  have := DCAG.Sites.overPost_isDenseSubsite (J := J) (K := K) i (W k)
  exact hasGlobalPresentation_of_subsiteRestriction.{r, m, max u v, v} (J.over (W k))
    (Over.post i) (R.over (i.obj (W k))) (M.over (i.obj (W k))) (hpres k)

/-- **Stacks 03DM** for a dense subsite: a sheaf of modules is quasi-coherent if and only if its
restriction is. -/
theorem isQuasicoherentOnSite_subsiteRestriction_iff
    (M : _root_.SheafOfModules.{max u v m} R) :
    ((moduleRestrictionOfUniv.{r, max u v m} J i R).obj M).IsQuasicoherentOnSite ↔
      M.IsQuasicoherentOnSite :=
  ⟨isQuasicoherentOnSite_of_subsiteRestriction.{r, m} J i R M, fun hM ↦
    have : ∀ X : C, (Over.post (X := X) i).IsContinuous (J.over X) (K.over (i.obj X)) :=
      fun X ↦
        have := DCAG.Sites.overPost_isDenseSubsite (J := J) (K := K) i X
        inferInstance
    isQuasicoherentOnSite_restriction i R M hM⟩

end DCAG.SheafOfModules
