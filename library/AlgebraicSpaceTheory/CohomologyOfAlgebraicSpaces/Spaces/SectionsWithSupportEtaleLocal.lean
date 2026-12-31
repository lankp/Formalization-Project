/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupportEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompCocontinuous
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.RingTheory.Etale.Finite

/-!
# The support of a section and étale morphisms

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces. An étale chart of `X` is an étale chart of
`Y`, and the sections of `f⁻¹F` over it are those of `F`. The support of a section is the same in
both cases.

## Main definitions

* `AlgebraicGeometry.Space.etaleAbelianRestriction`: the inverse image of abelian sheaves along `f`.

## Main results

* `AlgebraicGeometry.Space.supportOfSection_etaleAbelianRestriction`: the support of a section of
  `f⁻¹F` is its support as a section of `F`.
* `AlgebraicGeometry.Space.sectionSupportedOn_etaleAbelianRestriction_iff`: a section of `f⁻¹F` has
  support in `|f|⁻¹ T` if and only if it has support in `T` as a section of `F`.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 0A4L](https://stacks.math.columbia.edu/tag/0A4L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The inverse image of abelian sheaves along an étale morphism `f : X ⟶ Y`: the restriction to the
étale charts of `X`. -/
abbrev etaleAbelianRestriction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{v} ⥤
      Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v} :=
  (smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous AddCommGrpCat.{v}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)

/-! ### The support of a section -/

/-- The largest open subset on which a section of `f⁻¹F` over a chart of `X` vanishes is the same
for the section as a section of `F`. -/
theorem largestOpenZeroLocus_etaleAbelianRestriction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (F : Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X.1)
    (σ : ((etaleAbelianRestriction.{v} B S hS f hf).obj F).obj.obj (op U)) :
    largestOpenZeroLocus B S hS X.1 ((etaleAbelianRestriction.{v} B S hS f hf).obj F) U σ =
      largestOpenZeroLocus B S hS Y.1 F ((smallEtalePostcomp B S hS f hf).obj U) σ := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨V, g, hzero, y, hy⟩ := hx
    exact ⟨(smallEtalePostcomp B S hS f hf).obj V,
      (smallEtalePostcomp B S hS f hf).map g, hzero, y, hy⟩
  · exact le_zeroImages_of_forall_imageInOpen B S hS X.1
      ((etaleAbelianRestriction.{v} B S hS f hf).obj F) U σ
      (largestOpenZeroLocus B S hS Y.1 F ((smallEtalePostcomp B S hS f hf).obj U) σ)
      (fun V g hg ↦ (largestOpenZeroLocus_restrict_iff B S hS Y.1 F
        ((smallEtalePostcomp B S hS f hf).obj U) σ
        ((smallEtalePostcomp B S hS f hf).obj V)
        ((smallEtalePostcomp B S hS f hf).map g)).2 hg)

/-- The support of a section of `f⁻¹F` over an étale chart of `X` is its support as a section of
`F`. -/
theorem supportOfSection_etaleAbelianRestriction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (F : Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X.1)
    (σ : ((etaleAbelianRestriction.{v} B S hS f hf).obj F).obj.obj (op U)) :
    supportOfSection B S hS X.1 ((etaleAbelianRestriction.{v} B S hS f hf).obj F) U σ =
      supportOfSection B S hS Y.1 F ((smallEtalePostcomp B S hS f hf).obj U) σ :=
  congrArg (fun W : TopologicalSpace.Opens
      (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) => W.1ᶜ)
    (largestOpenZeroLocus_etaleAbelianRestriction B S hS f hf F U σ)

/-- Let `U` be an étale chart of `X`. The inverse image in `|U|` of a subset `T` of `|Y|` is that of
`|f|⁻¹ T`. -/
theorem preimage_pointsMap_smallEtalePostcomp_obj_hom (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (U : SmallEtale B S hS X.1) :
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj
          ((smallEtalePostcomp B S hS f hf).obj U)))
        ((smallEtalePostcomp B S hS f hf).obj U).obj.hom ⁻¹' T =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom ⁻¹'
        (pointsMap B S hS X.1 f.hom ⁻¹' T) :=
  congrArg (fun g ↦ g ⁻¹' T)
    (pointsMap_comp B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))
      U.obj.hom f.hom)

/-- A section of `f⁻¹F` over an étale chart of `X` has support in `|f|⁻¹ T` if and only if it has
support in `T` as a section of `F`. -/
theorem sectionSupportedOn_etaleAbelianRestriction_iff (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1))
    (F : Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X.1)
    (σ : ((etaleAbelianRestriction.{v} B S hS f hf).obj F).obj.obj (op U)) :
    SectionSupportedOn B S hS X.1 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleAbelianRestriction.{v} B S hS f hf).obj F) U σ ↔
      SectionSupportedOn B S hS Y.1 T F ((smallEtalePostcomp B S hS f hf).obj U) σ := by
  unfold SectionSupportedOn
  rw [supportOfSection_etaleAbelianRestriction B S hS f hf F U σ,
    preimage_pointsMap_smallEtalePostcomp_obj_hom B S hS f hf T U]
  exact Iff.rfl

end AlgebraicGeometry.Space

end
