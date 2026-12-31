/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/SiteAxioms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# The coverings of the small étale site form a site

## Main results

* `AlgebraicGeometry.SmallEtale.isSite`: isomorphisms are coverings, and coverings compose and are
  stable under base change.

## References

* [Stacks Project, Tag 021C](https://stacks.math.columbia.edu/tag/021C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The two morphisms to `T` from a fibre product of morphisms over `T` agree. -/
private theorem over_hom_comp_eq_of_isPullback {C : Type*} [Category C] {T : C} {A U V : Over T}
    (f : A ⟶ U) (g : V ⟶ U) {P : C} {π₁ : P ⟶ A.left} {π₂ : P ⟶ V.left}
    (h : IsPullback π₁ π₂ f.left g.left) : π₁ ≫ A.hom = π₂ ≫ V.hom := by
  rw [← Over.w f, reassoc_of% h.w, Over.w g]

/-- A fibre product of morphisms over `T` is a fibre product in the slice over `T`. -/
private theorem isPullback_over_homMk {C : Type*} [Category C] {T : C} {A U V : Over T}
    (f : A ⟶ U) (g : V ⟶ U) {P : C} {π₁ : P ⟶ A.left} {π₂ : P ⟶ V.left}
    (h : IsPullback π₁ π₂ f.left g.left) :
    IsPullback (Over.homMk π₁ (over_hom_comp_eq_of_isPullback f g h) : Over.mk (π₂ ≫ V.hom) ⟶ A)
      (Over.homMk π₂ : Over.mk (π₂ ≫ V.hom) ⟶ V) f g :=
  IsPullback.of_map_of_faithful (Over.forget T) h

private theorem SmallEtale.isSite_aux {B : BigEtaleSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) :
    BaseChangeCond (IsCovering B S hS) := by
  intro 𝒰 h𝒰 V g
  let E : Covering B.Scheme :=
    ⟨𝒰.1.obj.left,
      𝒰.2.map (SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS)⟩
  obtain ⟨P, p₁, p₂, hpb, hcov⟩ :=
    B.coverings_isSite.2.2 E h𝒰 V.obj.left g.hom.left
  dsimp [E, PreZeroHypercover.map] at P p₁ p₂ hpb hcov
  have hEtale (i : 𝒰.2.I₀) : Etale (B.inclusion.map (p₂ i)) :=
    ((Scheme.ofArrows_mem_precoverage_iff (@Etale)).mp (by
      simpa only [IsEtaleCovering, Scheme.etalePrecoverage,
        PreZeroHypercover.presieve₀, PreZeroHypercover.map] using hcov.1)).2 i
  let Q (i : 𝒰.2.I₀) : SmallEtale B S hS :=
    ⟨Over.mk (p₂ i ≫ V.obj.hom), by
      change Etale (B.inclusion.map (p₂ i ≫ V.obj.hom))
      rw [Functor.map_comp]
      have := hEtale i
      infer_instance⟩
  have hpb' (i : 𝒰.2.I₀) : IsPullback (p₁ i) (p₂ i) (𝒰.2.f i).hom.left g.hom.left := hpb i
  let q₁ (i : 𝒰.2.I₀) : Q i ⟶ 𝒰.2.X i :=
    ObjectProperty.homMk (Over.homMk (p₁ i) (over_hom_comp_eq_of_isPullback _ _ (hpb' i)))
  let q₂ (i : 𝒰.2.I₀) : Q i ⟶ V := ObjectProperty.homMk (Over.homMk (p₂ i) rfl)
  refine ⟨Q, q₁, q₂, fun i ↦ ?_, ?_⟩
  · exact IsPullback.of_map_of_faithful (SmallEtale.inclusion B S hS)
      (isPullback_over_homMk _ _ (hpb' i))
  · simpa [SmallEtale.IsCovering, BigEtaleOver.IsCovering, PreZeroHypercover.map, Q,
      q₂] using hcov

/-- The coverings of the small étale site satisfy the axioms of a site. -/
@[stacks 021C "small_etale_site"]
lemma SmallEtale.isSite (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : IsSite (SmallEtale.IsCovering B S hS) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V f _
    exact B.coverings_isSite.1
      ((SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS).map f)
  · intro 𝒰 h𝒰 𝒱 h𝒱 h
    simpa [SmallEtale.IsCovering, BigEtaleOver.IsCovering, PreZeroHypercover.map,
      PreZeroHypercover.bind, PreZeroHypercover.pushforward] using
      B.coverings_isSite.2.1 _ h𝒰 _ h𝒱 (fun i ↦
        congrArg (SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS).obj (h i))
  · exact SmallEtale.isSite_aux hS

end AlgebraicGeometry
