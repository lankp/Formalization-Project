/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/FinitePushforward.lean,
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/PurityCriterion.lean and
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import SchemeTheory.Divisors.RelativeAssassinTwo.BaseChange
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# Relative assassins under isomorphisms, étale morphisms, base changes and finite direct images

## Main results

* `AlgebraicGeometry.relativeAssassin_eq_of_moduleIso`: isomorphic modules have the same relative
  assassin.
* `AlgebraicGeometry.mem_relativeAssassin_comp_iff_of_etale`: the relative assassin of the inverse
  image under an étale morphism is the inverse image of the relative assassin.
* `AlgebraicGeometry.map_mem_relativeAssassin_of_isPullback`,
  `AlgebraicGeometry.exists_mem_relativeAssassin_pullback`: a base change maps the relative assassin
  into the relative assassin, and every point of the latter has a preimage over each point of the
  new base with the same image.
* `AlgebraicGeometry.relativeAssassin_pushforward_eq_image`: the relative assassin of a finite
  direct image is the image of the relative assassin.

## References

* [Stacks Project, Tag 05AS](https://stacks.math.columbia.edu/tag/05AS)
* [Stacks Project, Tag 0CUD](https://stacks.math.columbia.edu/tag/0CUD)
* [Stacks Project, Tag 05DC](https://stacks.math.columbia.edu/tag/05DC)
* [Stacks Project, Tag 05K1](https://stacks.math.columbia.edu/tag/05K1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- Isomorphic modules have the same relative assassin. -/
theorem relativeAssassin_eq_of_moduleIso {X S : Scheme.{u}} (f : X ⟶ S)
    {F G : X.Modules} (e : F ≅ G) :
    DCAG.Divisors.relativeAssassin f F = DCAG.Divisors.relativeAssassin f G := by
  ext x
  simp only [DCAG.Divisors.mem_relativeAssassin,
    DCAG.Divisors.associatedPoints_congr ((Scheme.Modules.pullback (f.fiberι _)).mapIso e)]

/-- A point of a fibre of `f` belongs to the relative assassin of `F` if and only if it is an
associated point of the restriction of `F` to the fibre. -/
theorem fiberι_mem_relativeAssassin_iff {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) {s : S}
    (w : f.fiber s) :
    f.fiberι s w ∈ DCAG.Divisors.relativeAssassin f F ↔
      w ∈ DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  rw [DCAG.Divisors.mem_relativeAssassin]
  refine ⟨fun ⟨s', w', hw', h⟩ ↦ ?_, fun h ↦ ⟨s, w, h, rfl⟩⟩
  obtain rfl : s' = s := by rw [← f.apply_fiberι s' w', h, f.apply_fiberι]
  rwa [(f.fiberι _).isEmbedding.injective h] at hw'

/-- Let `i` be étale.  A point belongs to the relative assassin of `i^* F` along `i ≫ f` if and only
if its image belongs to the relative assassin of `F` along `f`. -/
theorem mem_relativeAssassin_comp_iff_of_etale {A B S : Scheme.{u}} (i : A ⟶ B)
    [Etale i] (f : B ⟶ S) [LocallyOfFiniteType f] (F : B.Modules) [F.IsQuasicoherent] (y : A) :
    y ∈ DCAG.Divisors.relativeAssassin (i ≫ f) ((Scheme.Modules.pullback i).obj F) ↔
      i y ∈ DCAG.Divisors.relativeAssassin f F := by
  obtain ⟨s, w, rfl⟩ : ∃ (s : S) (w : (i ≫ f).fiber s), (i ≫ f).fiberι s w = y :=
    ⟨_, (i ≫ f).asFiber y, (i ≫ f).fiberι_asFiber y⟩
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType f s
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType (i ≫ f) s
  have : Etale (f.fiberMap i s) :=
    MorphismProperty.of_isPullback (f.isPullback_fiberMap i s).flip inferInstance
  let e : (Scheme.Modules.pullback ((i ≫ f).fiberι s)).obj ((Scheme.Modules.pullback i).obj F) ≅
      (Scheme.Modules.pullback (f.fiberMap i s)).obj
        ((Scheme.Modules.pullback (f.fiberι s)).obj F) :=
    (Scheme.Modules.pullbackComp _ i).app F ≪≫
      (Scheme.Modules.pullbackCongr (f.fiberMap_fiberι i s).symm).app F ≪≫
        ((Scheme.Modules.pullbackComp _ (f.fiberι s)).app F).symm
  rw [← f.fiberι_fiberMap, fiberι_mem_relativeAssassin_iff, fiberι_mem_relativeAssassin_iff,
    DCAG.Divisors.associatedPoints_congr e, associatedPoints_eq_weaklyAssociatedPoints,
    associatedPoints_eq_weaklyAssociatedPoints]
  exact isWeaklyAssociatedPoint_pullback_iff_of_etale _ _ _

/-- In a cartesian square, the base change of `X` maps the relative assassin of the inverse image of
`F` into the relative assassin of `F`. -/
theorem map_mem_relativeAssassin_of_isPullback {X S X' S' : Scheme.{u}} {r : X' ⟶ X}
    {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (h : IsPullback r f' f g) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] {x : X'}
    (hx : x ∈ DCAG.Divisors.relativeAssassin f' ((Scheme.Modules.pullback r).obj F)) :
    r x ∈ DCAG.Divisors.relativeAssassin f F := by
  let e : (Scheme.Modules.pullback h.isoPullback.hom).obj
      ((Scheme.Modules.pullback (pullback.fst f g)).obj F) ≅ (Scheme.Modules.pullback r).obj F :=
    (Scheme.Modules.pullbackComp _ _).app F ≪≫
      (Scheme.Modules.pullbackCongr h.isoPullback_hom_fst).app F
  rw [← relativeAssassin_eq_of_moduleIso f' e] at hx
  have hx' : x ∈ DCAG.Divisors.relativeAssassin (h.isoPullback.hom ≫ pullback.snd f g)
      ((Scheme.Modules.pullback h.isoPullback.hom).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F)) := by
    rwa [h.isoPullback_hom_snd]
  have hfst := relativeAssassin_pullback_subset_preimage f g F
    ((mem_relativeAssassin_comp_iff_of_etale _ _ _ _).mp hx')
  rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, h.isoPullback_hom_fst] at hfst

/-- Let `x` be a point of the relative assassin of `F` along `f` and `s'` a point of `S'` with the
same image in `S`.  Then some point over `x` and `s'` lies in the relative assassin of the base
change. -/
theorem exists_mem_relativeAssassin_pullback {X S S' : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (g : S' ⟶ S) (F : X.Modules) [F.IsQuasicoherent] {x : X}
    (hx : x ∈ DCAG.Divisors.relativeAssassin f F) {s' : S'} (h : f x = g s') :
    ∃ y : ↑(pullback f g), pullback.fst f g y = x ∧ pullback.snd f g y = s' ∧
      y ∈ DCAG.Divisors.relativeAssassin (pullback.snd f g)
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F) := by
  let T : Scheme.Pullback.Triplet f g := .mk' x s' h
  obtain ⟨p, Z, hZ, hp⟩ := exists_isGenericPoint_mem_irreducibleComponents T.tensor
  refine ⟨T.SpecTensorTo p, T.fst_SpecTensorTo_apply p, T.snd_SpecTensorTo_apply p,
    (mem_relativeAssassin_pullback_iff f g F _).mpr ⟨?_, ?_⟩⟩
  · rwa [T.fst_SpecTensorTo_apply p]
  · let Good : (Σ T : Scheme.Pullback.Triplet f g, Spec T.tensor) → Prop :=
      fun z ↦ ∃ Z ∈ irreducibleComponents (Spec z.1.tensor), IsGenericPoint z.2 Z
    have he := (Scheme.Pullback.carrierEquiv (f := f) (g := g)).apply_symm_apply ⟨T, p⟩
    exact (congrArg Good he).mpr ⟨Z, hZ, hp⟩

/-- The relative assassin of the direct image of a module under a finite morphism is the image of
the relative assassin of the module.  See also [Stacks, Tag 0CUD]. -/
theorem relativeAssassin_pushforward_eq_image {Z X T : Scheme.{u}} (q : Z ⟶ X) (h : X ⟶ T)
    [IsFinite q] [LocallyOfFiniteType h] [LocallyOfFiniteType (q ≫ h)] (G : Z.Modules)
    [G.IsQuasicoherent] :
    DCAG.Divisors.relativeAssassin h ((Scheme.Modules.pushforward q).obj G) =
      q '' DCAG.Divisors.relativeAssassin (q ≫ h) G := by
  rw [← relativeWeaklyAssociatedPoints_eq_relativeAssassin h,
    relativeWeaklyAssociatedPoints_pushforward_eq_image,
    relativeWeaklyAssociatedPoints_eq_relativeAssassin]

end AlgebraicGeometry
