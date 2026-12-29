/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/SiteAxioms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale

/-!
# The étale site axioms

Let `B` be a big étale site containing a scheme `S`. The covering families specified for the
small étale category of `S`, for the big affine étale category over `S`, and for the small
affine étale category of `S` each satisfy the site axioms: they contain the singleton family
of an isomorphism, they are closed under composition, and they are stable under base change.

For the big étale category over `S` itself there is nothing to prove beyond the axioms for `B`,
since its covering families are by definition those of `B`.

## Main results

* `AlgebraicGeometry.SmallEtale.isSite` — the small étale covering families form a site.
* `AlgebraicGeometry.BigAffineEtale.isSite` — the standard étale covering families of affine
  objects over `S` form a site.
* `AlgebraicGeometry.SmallAffineEtale.isSite` — the covering families of the small affine
  étale category form a site.

## Implementation notes

That a class of covering families is a site is `CategoryTheory.IsSite` applied to the
family-valued covering predicate, which retains the chosen indexed families rather than only
the Grothendieck topology they generate.

In each case the three axioms are transported from the corresponding axioms for `B`. Base
change is the delicate one: the pullbacks are formed in `B`, and then shown to lie in the
relevant full subcategory — étale over `S` because étale morphisms are stable under base
change and composition, affine because the base change of a standard étale covering of an
affine object is again one. The resulting square is reflected back into the subcategory by
faithfulness of the inclusions.

## References

* [Stacks Project, Tag 021C](https://stacks.math.columbia.edu/tag/021C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A pullback square over the image of `f` and `g` in the base commutes over the slice base. -/
private theorem over_hom_comp_eq_of_isPullback {C : Type*} [Category C] {T : C} {A U V : Over T}
    (f : A ⟶ U) (g : V ⟶ U) {P : C} {π₁ : P ⟶ A.left} {π₂ : P ⟶ V.left}
    (h : IsPullback π₁ π₂ f.left g.left) : π₁ ≫ A.hom = π₂ ≫ V.hom := by
  rw [← Over.w f, reassoc_of% h.w, Over.w g]

/-- A pullback square of underlying morphisms lifts to a pullback square in the slice category. -/
private theorem isPullback_over_homMk {C : Type*} [Category C] {T : C} {A U V : Over T}
    (f : A ⟶ U) (g : V ⟶ U) {P : C} {π₁ : P ⟶ A.left} {π₂ : P ⟶ V.left}
    (h : IsPullback π₁ π₂ f.left g.left) :
    IsPullback (Over.homMk π₁ (over_hom_comp_eq_of_isPullback f g h) : Over.mk (π₂ ≫ V.hom) ⟶ A)
      (Over.homMk π₂ : Over.mk (π₂ ≫ V.hom) ⟶ V) f g :=
  IsPullback.of_map_of_faithful (Over.forget T) h

/-- **Stacks 021C, small étale site.** The étale covering families on the
small étale category of a scheme satisfy the axioms of a site. -/
@[stacks 021C "small_etale_site"]
public lemma SmallEtale.isSite (B : AlgebraicGeometry.BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : IsSite (SmallEtale.IsCovering B S hS) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V f _
    exact B.coverings_isSite.1
      ((SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS).map f)
  · intro 𝒰 h𝒰 𝒱 h𝒱 h
    simpa [SmallEtale.IsCovering, BigEtaleOver.IsCovering, PreZeroHypercover.map,
      PreZeroHypercover.bind, PreZeroHypercover.pushforward] using
      B.coverings_isSite.2.1 _ h𝒰 _ h𝒱 (fun i =>
        congrArg (SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS).obj (h i))
  · intro 𝒰 h𝒰 V g
    let E : Covering B.Scheme :=
      ⟨𝒰.1.obj.left,
        𝒰.2.map (SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS)⟩
    obtain ⟨P, p₁, p₂, hpb, hcov⟩ :=
      B.coverings_isSite.2.2 E h𝒰 V.obj.left g.hom.left
    dsimp [E, PreZeroHypercover.map] at P p₁ p₂ hpb hcov
    have hEtale (i : 𝒰.2.I₀) : Etale (B.inclusion.map (p₂ i)) :=
      ((Scheme.ofArrows_mem_precoverage_iff (@Etale)).mp (by
        simpa only [AlgebraicGeometry.IsEtaleCovering, Scheme.etalePrecoverage,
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

end AlgebraicGeometry
