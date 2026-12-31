/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource

/-!
# Morphisms of algebraic spaces locally of finite type

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_isSmooth`,
  `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isSmooth`: a smooth morphism is locally of
  finite presentation and locally of finite type.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation`,
  `AlgebraicGeometry.Space.isFiniteType_of_isFinitePresentation`: finite presentation implies finite
  type.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_comp`,
  `AlgebraicGeometry.Space.isLocallyOfFiniteType_isStableUnderBaseChange`: stability under
  composition and base change.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_comp`: the first factor of a composition locally
  of finite type is locally of finite type.

## References

* [Stacks Project, Tag 0462](https://stacks.math.columbia.edu/tag/0462)
* [Stacks Project, Tag 0464](https://stacks.math.columbia.edu/tag/0464)
* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 04AJ](https://stacks.math.columbia.edu/tag/04AJ)
* [Stacks Project, Tag 06MH](https://stacks.math.columbia.edu/tag/06MH)
* [Stacks Project, Tag 0AGC](https://stacks.math.columbia.edu/tag/0AGC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `P` implies `P'`, then `P'` holds on every étale chart when `P` does. -/
theorem holdsOnEveryEtaleChart_mono {P P' : MorphismProperty Scheme.{u}}
    (hPP' : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), P g → P' g)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : HoldsOnEveryEtaleChart B S hS P f) :
    HoldsOnEveryEtaleChart B S hS P' f :=
  fun U V a b h ha hb hab ↦ hPP' _ (hf U V a b h ha hb hab)

/-- **Stacks 04AJ.** A smooth morphism of algebraic spaces over `S` is locally of finite
presentation. -/
@[stacks 04AJ]
theorem isLocallyOfFinitePresentation_of_isSmooth
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsSmooth B S hS f) :
    IsLocallyOfFinitePresentation B S hS f :=
  holdsOnEveryEtaleChart_mono B S hS
    (fun g (_ : AlgebraicGeometry.Smooth g) ↦ by infer_instance)
    hf

/-- **Stacks 0464.** A morphism of algebraic spaces over `S` locally of finite presentation is
locally of finite type. -/
@[stacks 0464]
theorem isLocallyOfFiniteType_of_isLocallyOfFinitePresentation
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsLocallyOfFinitePresentation B S hS f) :
    IsLocallyOfFiniteType B S hS f :=
  holdsOnEveryEtaleChart_mono B S hS
    (fun g (_ : AlgebraicGeometry.LocallyOfFinitePresentation g) ↦ by infer_instance)
    hf

/-- **Stacks 0464.** A morphism of algebraic spaces over `S` of finite presentation is of finite
type. -/
@[stacks 0464]
theorem isFiniteType_of_isFinitePresentation
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsFinitePresentation B S hS f) :
    IsFiniteType B S hS f :=
  ⟨isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1, hf.2.1⟩

/-- **Stacks 06MH.** A smooth morphism of algebraic spaces over `S` is locally of finite type. -/
@[stacks 06MH]
theorem isLocallyOfFiniteType_of_isSmooth
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsSmooth B S hS f) :
    IsLocallyOfFiniteType B S hS f :=
  isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
    (isLocallyOfFinitePresentation_of_isSmooth B S hS hf)

/-- **Stacks 03XG, locally of finite type.** A composition of two morphisms of algebraic spaces over
`S` locally of finite type is locally of finite type. -/
@[stacks 03XG "locally of finite type"]
theorem isLocallyOfFiniteType_comp
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsLocallyOfFiniteType B S hS f)
    (hg : IsLocallyOfFiniteType B S hS g) :
    IsLocallyOfFiniteType B S hS (f ≫ g) :=
  holdsOnEveryEtaleChart_comp B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget hF hG hH f g hf hg

/-- **Stacks 03XH, locally of finite type.** Morphisms of algebraic spaces over `S` locally of
finite type are stable under base change. -/
@[stacks 03XH "locally of finite type"]
theorem isLocallyOfFiniteType_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFiniteType B S hS f.hom) :=
  holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget

/-- Let `P` be a property of morphisms of schemes which is étale local on the source and target and
inherited by the first factor of a composition. If `P` holds on every étale chart of `f ≫ g`, it
holds on every étale chart of `f`. -/
theorem holdsOnEveryEtaleChart_of_comp
    (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    (hcancel : ∀ {X Y Z : Scheme.{u}} (u : X ⟶ Y) (v : Y ⟶ Z), P (u ≫ v) → P u)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hfg : HoldsOnEveryEtaleChart B S hS P (f ≫ g)) :
    HoldsOnEveryEtaleChart B S hS P f := by
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hH.exists_atlas
  obtain ⟨V, b, k, hbk, hbSurj, hbEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hG hH g W c hcSurj hcEtale
  obtain ⟨U, a, h, hah, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V b hbSurj hbEtale
  have hsq : yoneda.map (h ≫ k) ≫ c = a ≫ f ≫ g := by
    rw [Functor.map_comp, Category.assoc, ← hbk, ← Category.assoc, ← hah, Category.assoc]
  have hcomp : P ((BigFppfOver.toScheme B S hS).map (h ≫ k)) :=
    hfg U W a c (h ≫ k) haEtale hcEtale hsq
  have hPh : P ((BigFppfOver.toScheme B S hS).map h) :=
    hcancel _ ((BigFppfOver.toScheme B S hS).map k)
      (by simpa only [Functor.map_comp] using hcomp)
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hF hG f).mpr
    ⟨U, V, a, b, h, haEtale, hbEtale, haSurj, hah.symm, hPh⟩

/-- **Stacks 0462.** If a composition of morphisms of algebraic spaces over `S` is locally of finite
type, so is its first factor. -/
@[stacks 0462, stacks 0AGC "part (1): locally of finite type",
  ega "I 6.6.6" "(v)", ega "IV 1.3.4" "(v)"]
theorem isLocallyOfFiniteType_of_comp
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hfg : IsLocallyOfFiniteType B S hS (f ≫ g)) :
    IsLocallyOfFiniteType B S hS f :=
  holdsOnEveryEtaleChart_of_comp B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (fun u v _ ↦ locallyOfFiniteType_of_comp u v) hF hG hH f g hfg

end AlgebraicGeometry.Space

end
