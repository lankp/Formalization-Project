/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.RingTheory.Etale.QuasiFinite
public import SchemeTheory.Descent.EtaleLocal.Characterization
public import SchemeTheory.Descent.EtaleLocal.FiniteType
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Stability

/-!
# Local finite type on one étale chart

A morphism of algebraic spaces is locally of finite type if the chart morphism of one étale chart
with surjective source chart is so.

## References

* [Stacks Project, Tag 040Y](https://stacks.math.columbia.edu/tag/040Y)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 06LT](https://stacks.math.columbia.edu/tag/06LT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Étale squares of schemes -/

/-- Let `U ⟶ X₀` and `V ⟶ Y₀` be étale morphisms of schemes, and let `U ⟶ V` lie over a morphism `X₀
⟶ Y₀` that is locally of finite type. Then `U ⟶ V` is locally of finite type. -/
theorem locallyOfFiniteType_of_etale_square {X₀ Y₀ U V : Scheme.{u}}
    {f : X₀ ⟶ Y₀} {a : U ⟶ X₀} {b : V ⟶ Y₀} {k : U ⟶ V}
    (ha : Etale a) (hb : Etale b) (hcomm : k ≫ b = a ≫ f)
    (hf : LocallyOfFiniteType f) : LocallyOfFiniteType k :=
  (IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams f
    isEtaleLocalOnSourceAndTarget_locallyOfFiniteType).mp hf a b k ha hb hcomm

/-- Let `U ⟶ X₀` be étale and surjective and `V ⟶ Y₀` étale, and let `U ⟶ V` be locally of finite
type and lie over a morphism `X₀ ⟶ Y₀`. Then `X₀ ⟶ Y₀` is locally of finite type. -/
theorem locallyOfFiniteType_of_surjective_etale_square {X₀ Y₀ U V : Scheme.{u}}
    {f : X₀ ⟶ Y₀} {a : U ⟶ X₀} {b : V ⟶ Y₀} {k : U ⟶ V}
    (hsurj : Surjective a) (ha : Etale a) (hb : Etale b) (hcomm : k ≫ b = a ≫ f)
    (hk : LocallyOfFiniteType k) : LocallyOfFiniteType f :=
  (IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram f
    isEtaleLocalOnSourceAndTarget_locallyOfFiniteType).mpr
      ⟨U, V, a, b, k, ha, hb, hsurj.surj, hcomm, hk⟩

/-! ### Morphisms of algebraic spaces -/

/-- Let `U' ⟶ X` have a property `P` of schemes after every base change. Then the projection of `U₀
×_X U'` to `U₀` has `P`. -/
private theorem property_map_fst'_of_presheaf {P : MorphismProperty Scheme.{u}}
    {U₀ U' : BigFppfOver B S hS} {R : yoneda.obj U₀ ⟶ X} {O : yoneda.obj U' ⟶ X}
    (hR : yoneda.relativelyRepresentable R)
    (hO : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf O) :
    P ((BigFppfOver.toScheme B S hS).map (hR.fst' O)) :=
  hO.property R (yoneda.map (hR.snd O)) (hR.fst' O) (hR.isPullback' O).flip

/-- A morphism of algebraic spaces is locally of finite type if the chart morphism of one étale
chart with surjective source chart is so. -/
theorem isLocallyOfFiniteType_of_holdsOnSurjectiveEtaleChart {f : X ⟶ Y}
    (h : HoldsOnSurjectiveEtaleChart B S hS
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f) :
    IsLocallyOfFiniteType B S hS f := by
  set T := BigFppfOver.toScheme B S hS with hT
  obtain ⟨U, V, a, b, k, ha, hb, haSurj, hab, hPab⟩ := h
  intro U' V' a' b' h' ha' hb' hab'
  have hw : yoneda.map (ha'.rep.fst' a) ≫ a' = yoneda.map (ha'.rep.snd a) ≫ a :=
    (ha'.rep.isPullback' a).w
  have hu₀ : Etale (T.map (ha'.rep.snd a)) := ha'.property_snd a
  have hu : Etale (T.map (ha'.rep.fst' a)) := property_map_fst'_of_presheaf B S hS ha'.rep ha
  have huSurj : Surjective (T.map (ha'.rep.fst' a)) :=
    property_map_fst'_of_presheaf B S hS ha'.rep haSurj
  have hv₀ : Etale (T.map (hb.rep.snd b')) := hb.property_snd b'
  have hv : Etale (T.map (hb.rep.fst' b')) := property_map_fst'_of_presheaf B S hS hb.rep hb'
  have hcompat : yoneda.map (ha'.rep.snd a ≫ k) ≫ b =
      yoneda.map (ha'.rep.fst' a ≫ h') ≫ b' := by
    simp only [Functor.map_comp, Category.assoc]
    rw [hab, hab', ← Category.assoc, ← Category.assoc, hw]
  have hk : hb.rep.lift' (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat ≫
      hb.rep.fst' b' = ha'.rep.snd a ≫ k := hb.rep.lift'_fst _ _ _
  have hk₀ : hb.rep.lift' (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat ≫
      hb.rep.snd b' = ha'.rep.fst' a ≫ h' := hb.rep.lift'_snd _ _ _
  have hPk : LocallyOfFiniteType (T.map (hb.rep.lift'
      (ha'.rep.snd a ≫ k) (ha'.rep.fst' a ≫ h') hcompat)) :=
    locallyOfFiniteType_of_etale_square hu₀ hv
      (by simpa only [Functor.map_comp] using congrArg T.map hk) hPab
  exact locallyOfFiniteType_of_surjective_etale_square huSurj hu hv₀
    (by simpa only [Functor.map_comp] using congrArg T.map hk₀) hPk

end AlgebraicGeometry.Space

end
