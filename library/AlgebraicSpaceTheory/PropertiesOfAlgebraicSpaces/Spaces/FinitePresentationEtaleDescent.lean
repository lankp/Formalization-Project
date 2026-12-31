/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationSurjectiveEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationFromCoherence

/-!
# Finite presentation descends along surjective étale morphisms of algebraic spaces

Let $f \colon Y \to X$ be a surjective étale morphism of algebraic spaces and $M$ a module on $X$.
If $f^*M$ is of finite presentation, so is $M$.

## Main results

* `SheafOfModules.isFinitePresentationOnSite_of_coversTop`: finite presentation on a site from a
  covering of the final object.
* `AlgebraicGeometry.Space.isFinitePresentationOnSite_of_etaleModulePullback`: the descent, for the
  restriction of sections.
* `AlgebraicGeometry.Space.isFinitePresentationOnSite_of_modulePullback`: the descent, for the
  pullback of modules.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 05VR](https://stacks.math.columbia.edu/tag/05VR)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace SheafOfModules

universe v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A sheaf of modules is of finite presentation if it has a finite global presentation on each
member of a family which covers the final object. -/
theorem isFinitePresentationOnSite_of_coversTop (M : SheafOfModules.{w} R) {I : Type*}
    (U : I → C) (hU : J.CoversTop U) (h : ∀ i, (M.over (U i)).HasFiniteGlobalPresentation) :
    M.IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation W := by
    refine ⟨{g : Over W // (Sieve.ofObjects U W).arrows g.hom}, fun g ↦ g.1.left,
      fun g ↦ g.1.hom, ?_, fun g ↦ ?_⟩
    · have hEq : Sieve.ofArrows (fun g : {g : Over W // (Sieve.ofObjects U W).arrows g.hom} ↦
          g.1.left) (fun g ↦ g.1.hom) = Sieve.ofObjects U W := by
        refine le_antisymm ?_ ?_
        · intro T a ha
          obtain ⟨g, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
          exact (Sieve.ofObjects U W).downward_closed g.2 b
        · intro T a ha
          exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨Over.mk a, ha⟩, 𝟙 T, by simp⟩
      rw [hEq]
      exact hU W
    · obtain ⟨i, ⟨b⟩⟩ := g.2
      exact DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_overMap
        M b (h i)

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

section Slices

variable (f : Y ⟶ X) (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)

/-- The equivalence of the slices at an étale chart $V$ of $Y$ and at $V$ as an étale chart of $X$.
-/
private noncomputable abbrev sliceEquivalence : Over V ≌ Over
    ((ringedSitePostcomp B S hS f hf).obj V) :=
  SmallEtale.postcompOverEquivalence B S hS f hf V

private instance : (sliceEquivalence B S hS f hf V).functor.IsContinuous
    ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
    ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V)) :=
  SmallEtale.isContinuous_overPostcomp B S hS f hf V

private instance : (sliceEquivalence B S hS f hf V).inverse.IsContinuous
    ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V))
    ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V) :=
  SmallEtale.isContinuous_postcompOverInverse B S hS f hf V

/-- The structure sheaf of $Y$ on the slice at $V$ is the restriction of that of $X$. -/
private def sliceRingHom :
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).over V ⟶
      ((sliceEquivalence B S hS f hf V).functor.sheafPushforwardContinuous RingCat.{u}
        ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
        ((smallEtaleRingedSite B S hS X.1 X.2).J.over
          ((ringedSitePostcomp B S hS f hf).obj V))).obj
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          ((ringedSitePostcomp B S hS f hf).obj V)) := 𝟙 _

/-- The structure sheaf of $X$ on the slice at $V$ is the restriction of that of $Y$. -/
private def sliceInverseRingHom :
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
        ((ringedSitePostcomp B S hS f hf).obj V) ⟶
      ((sliceEquivalence B S hS f hf V).inverse.sheafPushforwardContinuous RingCat.{u}
        ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V))
        ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)).obj
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).over V) :=
  𝟙 _

/-- The equivalence of the modules on the two slices, for modules in any universe. -/
private noncomputable def sliceModuleEquivalence :=
  SheafOfModules.pushforwardPushforwardEquivalence (sliceEquivalence B S hS f hf V)
    (sliceRingHom B S hS f hf V) (sliceInverseRingHom B S hS f hf V)
    (by ext : 2; exact rfl) (by ext : 2; exact rfl)

/-- The restriction of $f^*M$ to the slice at $V$ is that of $M$. -/
private noncomputable def slicePullbackIso (M : Modules.{u, u} B S hS X.1 X.2) :
    (SheafOfModules.pushforward.{u} (sliceRingHom B S hS f hf V)).obj
        (M.over ((ringedSitePostcomp B S hS f hf).obj V)) ≅
      ((etaleModulePullback B S hS f hf).obj M).over V :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

end Slices

/-- Let $f \colon Y \to X$ be étale and $V$ an étale chart of $Y$.  If the restriction of $f^*M$ to
$V$ has a finite global presentation, so has the restriction of $M$ to $V$. -/
theorem hasFiniteGlobalPresentation_over_postcomp_of (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C) :
    (((etaleModulePullback B S hS f hf).obj M).over V).HasFiniteGlobalPresentation →
      (M.over ((ringedSitePostcomp B S hS f hf).obj V)).HasFiniteGlobalPresentation := by
  intro h
  let ψ := sliceInverseRingHom B S hS f hf V
  let MV := (SheafOfModules.pushforward.{u} (sliceRingHom B S hS f hf V)).obj
    (M.over ((ringedSitePostcomp B S hS f hf).obj V))
  let G := SheafOfModules.pushforward.{u + 1} ψ
  have : G.IsLeftAdjoint :=
    (sliceModuleEquivalence.{u, u + 1} B S hS f hf V).symm.isLeftAdjoint_functor
  have hG : PreservesColimitsOfSize.{u + 1, u + 1} G := inferInstance
  have h' := DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_of_functor
    (F := G) MV _ hG ⟨fun _ _ ↦ rfl⟩
    (DCAG.SheafOfModules.pushforwardUliftIso.{u + 1, u, u, u, u + 1} ψ (SheafOfModules.unit _))
    (DCAG.SheafOfModules.pushforwardUliftIso.{u + 1, u, u, u, u + 1} ψ MV)
    (SheafOfModules.HasFiniteGlobalPresentation.of_iso (slicePullbackIso B S hS f hf V M).symm h)
  exact SheafOfModules.HasFiniteGlobalPresentation.of_iso
    ((sliceModuleEquivalence.{u, u} B S hS f hf V).unitIso.app
      (M.over ((ringedSitePostcomp B S hS f hf).obj V))).symm h'

/-- Let $f \colon Y \to X$ be étale with $f^*M$ of finite presentation, and let $W$ be an étale
chart of $X$ with a morphism to an étale chart of $Y$. Then $W$ is covered by étale charts of $X$ on
which $M$ has a finite global presentation. -/
private theorem ofObjects_hasFiniteGlobalPresentation_mem (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (hN : ((etaleModulePullback B S hS f hf).obj M).IsFinitePresentationOnSite)
    (V₀ : SmallEtale B S hS Y.1) {W : (smallEtaleRingedSite B S hS X.1 X.2).C}
    (a : W ⟶ (ringedSitePostcomp B S hS f hf).obj V₀) :
    Sieve.ofObjects (fun z : {Z : (smallEtaleRingedSite B S hS X.1 X.2).C //
      (M.over Z).HasFiniteGlobalPresentation} ↦ z.1) W ∈
        (smallEtaleRingedSite B S hS X.1 X.2).J W := by
  obtain ⟨I₁, W₁, g₁, hcov₁, hpres₁⟩ := hN.locally_hasFiniteGlobalPresentation
    ((SmallEtale.postcompOverInverse B S hS f hf V₀).obj (Over.mk a)).left
  have hle : Sieve.functorPushforward (ringedSitePostcomp B S hS f hf) (Sieve.ofArrows W₁ g₁) ≤
      Sieve.ofObjects (fun z : {Z : (smallEtaleRingedSite B S hS X.1 X.2).C //
        (M.over Z).HasFiniteGlobalPresentation} ↦ z.1) _ := by
    rintro T p ⟨Z₀, p₀, q, hp₀, rfl⟩
    obtain ⟨i, b, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hp₀
    exact ⟨⟨_, hasFiniteGlobalPresentation_over_postcomp_of B S hS f hf M (W₁ i) (hpres₁ i)⟩,
      ⟨q ≫ (ringedSitePostcomp B S hS f hf).map b⟩⟩
  have hobj := (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering hle
    ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS f hf).cover_preserve hcov₁)
  exact (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering (fun _ _ hb ↦ hb)
    ((smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable
      ((Over.forget ((smallEtalePostcomp B S hS f hf).obj V₀)).mapIso
        ((SmallEtale.postcompOverCounitIso B S hS f hf V₀).app (Over.mk a))).inv hobj)

/-- Let $f \colon Y \to X$ be étale and surjective. If the restriction $f^*M$ of sections is of
finite presentation, so is $M$. -/
theorem isFinitePresentationOnSite_of_etaleModulePullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (hsurj : IsSurjective B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hN : ((etaleModulePullback B S hS f hf).obj M).IsFinitePresentationOnSite) :
    M.IsFinitePresentationOnSite := by
  obtain ⟨V₀, hV₀⟩ := exists_surjective_smallEtale_chart B S hS Y.1 Y.2
  have hcovU₀ : (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun _ : PUnit.{u + 2} ↦ (ringedSitePostcomp B S hS f hf).obj V₀) :=
    SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2
      ((smallEtalePostcomp B S hS f hf).obj V₀)
      (isSurjective_smallEtalePostcomp_obj_hom B S hS f hf hsurj V₀ hV₀)
  refine SheafOfModules.isFinitePresentationOnSite_of_coversTop M
    (fun z : {Z : (smallEtaleRingedSite B S hS X.1 X.2).C //
      (M.over Z).HasFiniteGlobalPresentation} ↦ z.1) (fun W ↦ ?_) (fun z ↦ z.2)
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.transitive (hcovU₀ W) _ fun W' g hg ↦ ?_
  obtain ⟨-, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ g).mp hg
  exact (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering
    (fun _ _ hb ↦ (Sieve.mem_ofObjects_iff _ _).2 ((Sieve.mem_ofObjects_iff _ _).1 hb))
    (ofObjects_hasFiniteGlobalPresentation_mem B S hS f hf M hN V₀ a)

/-- Let $f \colon Y \to X$ be étale and surjective. If $f^*M$ is of finite presentation, so is $M$
([Stacks, Tag 05VR]). -/
@[stacks 05VR "(3), for modules of finite presentation"]
theorem isFinitePresentationOnSite_of_modulePullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (hsurj : IsSurjective B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hN : ((modulePullback B S hS f).obj M).IsFinitePresentationOnSite) :
    M.IsFinitePresentationOnSite :=
  isFinitePresentationOnSite_of_etaleModulePullback B S hS f hf hsurj M
    (SheafOfModules.IsFinitePresentationOnSite.of_iso
      ((modulePullbackIsoEtaleModulePullback B S hS f hf).app M) hN)

end AlgebraicGeometry.Space
