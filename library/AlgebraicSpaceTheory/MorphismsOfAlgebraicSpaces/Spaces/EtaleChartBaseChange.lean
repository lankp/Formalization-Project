/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent

/-!
# Base change of étale-local properties of morphisms of algebraic spaces

A property of morphisms of schemes which is étale local on the source and target and stable under
base change induces a property of morphisms of algebraic spaces with the same stability. Along
morphisms which are étale after every representable base change, no locality is needed.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_of_isPullback`: base change along a representable
  étale morphism.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_isStableUnderBaseChange`: base change along an
  arbitrary morphism.
* `AlgebraicGeometry.Space.isEtale_of_isOpenImmersion`: an open immersion is étale.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03MO](https://stacks.math.columbia.edu/tag/03MO)
* [Stacks Project, Tag 0AMM](https://stacks.math.columbia.edu/tag/0AMM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open immersions are relatively étale -/

/-- Morphisms of the site whose underlying morphism of schemes is an open immersion are étale. -/
theorem inverseImage_isOpenImmersion_le_inverseImage_etale :
    MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) ≤
      MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) := by
  intro U V i hi
  have : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) := hi
  exact inferInstanceAs (AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map i))

/-- An open immersion of algebraic spaces over `S` is étale after every representable base change.
-/
theorem presheaf_etale_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsOpenImmersion B S hS f) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f :=
  MorphismProperty.relative_monotone
    (inverseImage_isOpenImmersion_le_inverseImage_etale B S hS) _ hf

/-- An open immersion of algebraic spaces over `S` is étale. -/
theorem isEtale_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsOpenImmersion B S hS f) : IsEtale B S hS f :=
  isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS hf)

/-! ### Base change of condition (1) of Stacks 03MJ along a relatively étale morphism -/

/-- A property of morphisms of schemes which holds on every étale chart of `f : X ⟶ Y` holds on
every étale chart of its base change along a morphism `g : Z ⟶ Y` which is étale after every
representable base change. -/
theorem holdsOnEveryEtaleChart_of_isPullback {P : MorphismProperty Scheme.{u}}
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hg : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hf : HoldsOnEveryEtaleChart B S hS P f) :
    HoldsOnEveryEtaleChart B S hS P p := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  have hq := presheaf_of_isPullback B S hS sq hg
  intro U V a b h ha hb hcomm
  refine hf U V (a ≫ q) (b ≫ g) h
    (MorphismProperty.comp_mem _ a q ha hq)
    (MorphismProperty.comp_mem _ b g hb hg) ?_
  rw [← Category.assoc, hcomm, Category.assoc, sq.w, Category.assoc]

/-- The base change of a flat morphism of algebraic spaces over `S` along a morphism which is étale
after every representable base change is flat. The general case is [Stacks, Tag 03MO]. -/
theorem isFlat_of_isPullback
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hg : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hf : IsFlat B S hS f) :
    IsFlat B S hS p :=
  holdsOnEveryEtaleChart_of_isPullback B S hS sq hg hf

/-! ### Base change along an arbitrary morphism, for an étale-local property -/

/-- In a category with fibre products let `W = X ×[Z] Y` be a fibre product, and let `H` be the
fibre product over `Z` of `a : U ⟶ Y` and `d : D ⟶ X`. The induced morphism `H ⟶ W` has every
property of `a` and `d` which is stable under base change and composition. -/
private theorem exists_comp_eq_of_isPullback {C : Type*} [Category* C] [HasPullbacks C]
    {W X Y Z U D H : C} {p : W ⟶ Y} {q : W ⟶ X} {g : Y ⟶ Z} {f : X ⟶ Z} (sq : IsPullback p q g f)
    {a : U ⟶ Y} {d : D ⟶ X} {r : H ⟶ U} {s : H ⟶ D} (sqH : IsPullback r s (a ≫ g) (d ≫ f)) :
    ∃ c : H ⟶ W, c ≫ q = s ≫ d ∧ ∀ Q : MorphismProperty C,
      Q.IsStableUnderBaseChange → Q.IsStableUnderComposition → Q a → Q d → Q c := by
  have hJ : IsPullback (pullback.fst q d) (pullback.snd q d) q d := IsPullback.of_hasPullback q d
  have hJY : IsPullback (pullback.fst q d ≫ p) (pullback.snd q d) g (d ≫ f) := hJ.paste_horiz sq
  let j : H ⟶ pullback q d := hJY.lift (r ≫ a) s (by simpa only [Category.assoc] using sqH.w)
  have hj : j ≫ pullback.snd q d = s := hJY.lift_snd _ _ _
  have hHJ : IsPullback r j a (pullback.fst q d ≫ p) := by simpa [j] using sqH.of_bot' hJY
  refine ⟨j ≫ pullback.fst q d, ?_, fun Q _ _ ha hd ↦ MorphismProperty.comp_mem Q _ _
    (MorphismProperty.of_isPullback hHJ ha) (MorphismProperty.of_isPullback hJ.flip hd)⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hj]

/-- The property of morphisms of presheaves given by a property of schemes stable under base change
and composition is stable under both. -/
private theorem isStableUnder_presheaf (P : MorphismProperty Scheme.{u})
    (hb : P.IsStableUnderBaseChange) (hc : P.IsStableUnderComposition) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderComposition :=
  have := inverseImage_isStableUnderBaseChange B S hS hb
  have := inverseImage_isStableUnderComposition B S hS hc
  ⟨MorphismProperty.relative_isStableUnderBaseChange _,
    MorphismProperty.relative_isStableUnderComposition _⟩

/-- **Stacks 0AMM.** Let `P` be a property of morphisms of schemes which is étale local on the
source and target and stable under base change. Then the property of morphisms of algebraic spaces
over `S` that `P` holds on every étale chart is stable under base change. -/
@[stacks 0AMM]
theorem holdsOnEveryEtaleChart_isStableUnderBaseChange
    (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsStableUnderBaseChange] :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart B S hS P f.hom) := by
  refine ⟨fun {X Y Y' Z f g f' g'} sq hf ↦ ?_⟩
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨hEb, hEc⟩ := isStableUnder_presheaf B S hS (@AlgebraicGeometry.Etale.{u})
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange etale_isStableUnderComposition.{u}
  obtain ⟨hRb, hRc⟩ := isStableUnder_presheaf B S hS (@AlgebraicGeometry.Surjective.{u})
    inferInstance surjective_isStableUnderComposition.{u}
  obtain ⟨V, b, hbSurj, hbEtale⟩ := Z.property.exists_atlas
  obtain ⟨U, a, h, hab, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS Y.property Z.property g.hom V b
      hbSurj hbEtale
  obtain ⟨D, d, hdSurj, hdEtale⟩ := X.property.exists_atlas
  let rV := hbEtale.rep.fst' (d ≫ f.hom)
  let rD := hbEtale.rep.snd (d ≫ f.hom)
  have hpbR : IsPullback (yoneda.map rV) (yoneda.map rD) b (d ≫ f.hom) :=
    hbEtale.rep.isPullback' (d ≫ f.hom)
  have hpbH : IsPullback (yoneda.map (pullback.fst h rV)) (yoneda.map (pullback.snd h rV ≫ rD))
      (a ≫ g.hom) (d ≫ f.hom) := by
    simpa only [Functor.map_comp, ← hab] using
      ((IsPullback.of_hasPullback h rV).map yoneda).paste_vert hpbR
  obtain ⟨c, hc, hQ⟩ :=
    exists_comp_eq_of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq) hpbH
  have hrD := hEb.of_isPullback hpbR hbEtale
  have hPbase : P (T.map (pullback.snd h rV)) :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback h rV).map T)
      (hf U V a b h haEtale hbEtale hab.symm)
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP Y'.property X.property g'.hom).mpr
    ⟨_, _, c, yoneda.map rD ≫ d, pullback.snd h rV, hQ _ hEb hEc haEtale hdEtale,
      hEc.comp_mem _ _ hrD hdEtale, hQ _ hRb hRc haSurj hdSurj, by simp [hc], hPbase⟩

end AlgebraicGeometry.Space

end
