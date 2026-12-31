/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/SmallEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismCriteria
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Base change between small étale sites

## Main definitions

* `AlgebraicGeometry.smallEtaleBaseChange`: base change along a morphism `f : T ⟶ S` of a big étale
  site, as a functor from the small étale site of `S` to that of `T`.

## Main results

* `AlgebraicGeometry.preservesFiniteLimits_smallEtaleBaseChange`: base change preserves finite
  limits.
* `AlgebraicGeometry.smallEtaleBaseChange_isCovering`,
  `AlgebraicGeometry.smallEtaleBaseChange_coverPreserving`: base change preserves coverings.
* `AlgebraicGeometry.smallEtaleBaseChange_isMorphismOfSites`: base change is a morphism of sites.
* `AlgebraicGeometry.smallEtaleSheafPullback_preservesFiniteLimits`: the inverse image of sheaves is
  exact.

## References

* [Stacks Project, Tag 021I](https://stacks.math.columbia.edu/tag/021I)
* [Stacks Project, Tag 03PX](https://stacks.math.columbia.edu/tag/03PX)
* [Stacks Project, Tag 03Q1](https://stacks.math.columbia.edu/tag/03Q1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u})

/-- A base change of a covering of a big étale site is a covering. -/
private lemma isCovering_of_isPullback {X Y : B.Scheme}
    (E : PreZeroHypercover.{u + 1} X) (hE : B.IsCovering ⟨X, E⟩) (g : Y ⟶ X)
    (P : E.I₀ → B.Scheme) (p₁ : ∀ i, P i ⟶ Y) (p₂ : ∀ i, P i ⟶ E.X i)
    (h : ∀ i, IsPullback (p₁ i) (p₂ i) g (E.f i)) :
    B.IsCovering ⟨Y, ⟨E.I₀, P, p₁⟩⟩ := by
  refine ⟨?_, hE.2⟩
  change (PreZeroHypercover.mk E.I₀ P p₁ |>.map B.inclusion).presieve₀ ∈
    Scheme.etalePrecoverage (B.inclusion.obj Y)
  apply Precoverage.mem_coverings_of_isPullback
    (f := fun i ↦ B.inclusion.map (E.f i))
    (hR := hE.1) (g := B.inclusion.map g)
    (p₁ := fun i ↦ B.inclusion.map (p₁ i))
    (p₂ := fun i ↦ B.inclusion.map (p₂ i))
  exact fun i ↦ (h i).map B.inclusion

/-- The base change along `f` of a covering of the big étale site over `S` is a covering. -/
private lemma isCovering_overPullback {S T : B.Scheme} (f : T ⟶ S)
    {X : Over S} (E : PreZeroHypercover.{u + 1} X)
    (hE : B.IsCovering ⟨X.left, E.map (Over.forget S)⟩) :
    B.IsCovering ⟨((Over.pullback f).obj X).left,
      (E.map (Over.pullback f)).map (Over.forget T)⟩ := by
  apply isCovering_of_isPullback B (E.map (Over.forget S)) hE
    (pullback.fst X.hom f)
    (fun i ↦ ((Over.pullback f).obj (E.X i)).left)
    (fun i ↦ ((Over.pullback f).map (E.f i)).left)
    (fun i ↦ pullback.fst (E.X i).hom f)
  intro i
  change IsPullback
    (pullback.lift (pullback.fst (E.X i).hom f ≫ (E.f i).left)
      (pullback.snd (E.X i).hom f) _)
    (pullback.fst (E.X i).hom f) (pullback.fst X.hom f) (E.f i).left
  exact baseChange_square (E.f i).left X.hom (E.X i).hom f (Over.w (E.f i))

/-- Base change along `f : T ⟶ S`: the functor that maps an étale scheme `X` over `S` to the étale
scheme `X ×[S] T` over `T`. -/
noncomputable def smallEtaleBaseChange {S T : B.Scheme} (f : T ⟶ S) :
    SmallEtale B S.obj S.property ⥤ SmallEtale B T.obj T.property :=
  (BigEtaleOver.IsEtaleOver B T.obj T.property).lift
    (SmallEtale.inclusion B S.obj S.property ⋙ Over.pullback f) fun X ↦
      MorphismProperty.of_isPullback (P := @Etale)
        ((IsPullback.of_hasPullback X.obj.hom f).map B.inclusion) X.property

/-- The object over `T` of the base change is the fibre product. -/
@[simp]
theorem smallEtaleBaseChange_obj_obj {S T : B.Scheme} (f : T ⟶ S)
    (X : SmallEtale B S.obj S.property) :
    ((smallEtaleBaseChange B f).obj X).obj = (Over.pullback f).obj X.obj := rfl

/-- Base change on the small étale sites is the restriction of base change on the slices. -/
theorem smallEtaleBaseChange_comp_inclusion {S T : B.Scheme} (f : T ⟶ S) :
    smallEtaleBaseChange B f ⋙ SmallEtale.inclusion B T.obj T.property =
      SmallEtale.inclusion B S.obj S.property ⋙ Over.pullback f := rfl

add_to_stacks 021I "commutative_diagram"
  AlgebraicGeometry.smallEtaleBaseChange_comp_inclusion

/-- Base change preserves the limits that base change on the slices preserves. -/
private lemma preservesLimit_smallEtaleBaseChange {S T : B.Scheme} (f : T ⟶ S)
    {J : Type} [Category J] (K : J ⥤ SmallEtale B S.obj S.property)
    [PreservesLimit K (SmallEtale.inclusion B S.obj S.property ⋙ Over.pullback f)] :
    PreservesLimit K (smallEtaleBaseChange B f) := by
  have := preservesLimit_of_natIso K
    (eqToIso (smallEtaleBaseChange_comp_inclusion B f).symm)
  exact preservesLimit_of_reflects_of_preserves
    (smallEtaleBaseChange B f) (SmallEtale.inclusion B T.obj T.property)

/-- Base change preserves fibre products. -/
@[ega "I 3.3.10" "special case"]
private instance preservesPullbacks_baseChange {S T : B.Scheme} (f : T ⟶ S) :
    PreservesLimitsOfShape WalkingCospan (smallEtaleBaseChange B f) :=
  ⟨preservesLimit_smallEtaleBaseChange B f _⟩

/-- Base change preserves the final object. -/
private instance preservesTerminal_baseChange {S T : B.Scheme} (f : T ⟶ S) :
    PreservesLimit (Functor.empty.{0} (SmallEtale B S.obj S.property))
      (smallEtaleBaseChange B f) :=
  preservesLimit_smallEtaleBaseChange B f _

/-- Base change preserves finite limits. -/
instance preservesFiniteLimits_smallEtaleBaseChange {S T : B.Scheme} (f : T ⟶ S) :
    PreservesFiniteLimits (smallEtaleBaseChange B f) := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (smallEtaleBaseChange B f) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (smallEtaleBaseChange B f)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- Base change is representably flat. -/
instance representablyFlat_smallEtaleBaseChange {S T : B.Scheme} (f : T ⟶ S) :
    RepresentablyFlat (smallEtaleBaseChange B f) :=
  flat_of_preservesFiniteLimits _

/-- The base change of a covering of the small étale site is a covering. -/
@[stacks 03PX "pullback of coverings"]
theorem smallEtaleBaseChange_isCovering {S T : B.Scheme} (f : T ⟶ S)
    (E : Covering (SmallEtale B S.obj S.property))
    (hE : SmallEtale.IsCovering B S.obj S.property E) :
    SmallEtale.IsCovering B T.obj T.property
      ⟨(smallEtaleBaseChange B f).obj E.1, E.2.map (smallEtaleBaseChange B f)⟩ := by
  change B.IsCovering _
  exact isCovering_overPullback B (T := B.obj T.obj T.property) f
    (E.2.map (SmallEtale.inclusion B S.obj S.property)) hE

add_to_stacks 03PX "direct image of a sheaf"
  CategoryTheory.Functor.op_comp_isSheaf_of_isSheaf

/-- Base change maps covering sieves to covering sieves. -/
theorem smallEtaleBaseChange_coverPreserving {S T : B.Scheme} (f : T ⟶ S) :
    CoverPreserving (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property) (smallEtaleBaseChange B f) := by
  apply coverPreserving_of_generators
    (smallEtaleBaseChange B f) (SmallEtale.precoverage B S.obj S.property)
    (SmallEtale.topology B T.obj T.property)
  intro X R hR
  obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S.obj S.property).1 hR
  rw [← PreZeroHypercover.sieve₀_map]
  exact Precoverage.generate_mem_toGrothendieck
    ((SmallEtale.mem_precoverage_iff B T.obj T.property).2
      ⟨E.map (smallEtaleBaseChange B f), rfl, smallEtaleBaseChange_isCovering B f ⟨X, E⟩ hE⟩)

/-- Base change is a continuous functor between the small étale sites. -/
@[stacks 021I "base_change_continuous"]
instance smallEtaleBaseChange_isContinuous {S T : B.Scheme} (f : T ⟶ S) :
    Functor.IsContinuous (smallEtaleBaseChange B f)
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property) :=
  Functor.isContinuous_iff_coverPreserving.2 (smallEtaleBaseChange_coverPreserving B f)

/-- Base change along `f : T ⟶ S` is a morphism of sites from the small étale site of `T` to that of
`S`. -/
@[stacks 021I "small_etale_morphism"]
instance smallEtaleBaseChange_isMorphismOfSites {S T : B.Scheme} (f : T ⟶ S) :
    IsMorphismOfSites.{u + 1} (smallEtaleBaseChange B f)
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property) := by
  let C := SmallEtale B S.obj S.property
  let D := SmallEtale B T.obj T.property
  let J := SmallEtale.topology B S.obj S.property
  let K := SmallEtale.topology B T.obj T.property
  let F := smallEtaleBaseChange B f
  have : RepresentablyFlat F := representablyFlat_smallEtaleBaseChange B f
  let eC := equivSmallModel.{u + 1} C
  let eD := equivSmallModel.{u + 1} D
  let J' := eC.inverse.inducedTopology J
  let K' := eD.inverse.inducedTopology K
  let F' := eC.inverse ⋙ F ⋙ eD.functor
  have : F.IsContinuous J K := smallEtaleBaseChange_isContinuous B f
  have : (eC.inverse ⋙ F).IsContinuous J' K :=
    Functor.isContinuous_comp eC.inverse F J' J K
  have : F'.IsContinuous J' K' :=
    Functor.isContinuous_comp (eC.inverse ⋙ F) eD.functor J' K K'
  have hF' : F'.IsMorphismOfSites J' K' :=
    Functor.isMorphismOfSites_of_representablyFlat F' J' K'
  have hF'root : _root_.IsMorphismOfSites.{u + 1} F' J' K' :=
    rootMorphismOfSites_of_small F' J' K' hF'
  have hC : _root_.IsMorphismOfSites.{u + 1} eC.functor J J' :=
    rootMorphismOfSites_of_equivalence eC J J'
  have hD : _root_.IsMorphismOfSites.{u + 1} eD.inverse K' K :=
    rootMorphismOfSites_of_equivalence_inverse eD K K'
  have hMid : _root_.IsMorphismOfSites.{u + 1} (F' ⋙ eD.inverse) J' K :=
    isMorphismOfSites_comp K K' J' F' eD.inverse
  have hAll : _root_.IsMorphismOfSites.{u + 1} (eC.functor ⋙ (F' ⋙ eD.inverse)) J K :=
    isMorphismOfSites_comp K J' J eC.functor (F' ⋙ eD.inverse)
  let i : eC.functor ⋙ (F' ⋙ eD.inverse) ≅ F := by
    dsimp [F']
    exact NatIso.ofComponents (fun X ↦
      (eD.unitIso.app (F.obj (eC.inverse.obj (eC.functor.obj X)))).symm ≪≫
        F.mapIso (eC.unitIso.app X).symm) (fun _ ↦ by simp)
  exact rootMorphismOfSites_of_iso i.symm J K hAll

/-- The inverse image of sheaves on the small étale sites preserves finite limits. -/
@[stacks 03Q1 "exact_sets"]
instance smallEtaleSheafPullback_preservesFiniteLimits {S T : B.Scheme} (f : T ⟶ S) :
    PreservesFiniteLimits
      ((smallEtaleBaseChange B f).sheafPullback (Type (u + 1))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)) := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := (smallEtaleBaseChange_isMorphismOfSites B f).hasExactLeftAdjoint
  exact preservesFiniteLimits_of_natIso (adj.leftAdjointUniq
    ((smallEtaleBaseChange B f).sheafAdjunctionContinuous (Type (u + 1))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)))

add_to_stacks 03Q1 "exact_sets" CategoryTheory.Adjunction.leftAdjoint_preservesColimits

add_to_stacks 021I "small_site_pushforward"
  CategoryTheory.Functor.sheafPushforwardContinuous_obj_obj_obj

end AlgebraicGeometry
