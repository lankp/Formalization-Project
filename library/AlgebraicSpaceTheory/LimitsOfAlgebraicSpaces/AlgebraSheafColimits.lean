/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafUnder
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.Pointwise

/-!
# Colimits of algebra sheaves on an algebraic space

A cocone of sheaves of commutative `𝒪_F`-algebras on the small étale site of an algebraic space `F`,
over a connected diagram, is a colimit if its sections over every affine étale chart of `F` are.

## Main definitions

* `DCAG.SheafSectionsColimit.isColimitOfSheafSections`: a cocone of sheaves on a site is a colimit
  if its sections over every object of the site are.
* `DCAG.SheafSectionsColimit.isColimitOfSheafSectionsDenseSubsite`: a cocone of sheaves on a site
  is a colimit if its sections over the objects of a dense subsite are.
* `AlgebraicGeometry.Space.AlgebraSheaf.chartSectionsFunctor`: the sections of an algebra sheaf over
  a fixed étale chart, as a functor on algebra sheaves.
* `AlgebraicGeometry.Space.AlgebraSheaf.isColimitOfIsColimitForget`: a cocone of algebra sheaves
  over a connected diagram is a colimit if the underlying cocone of sheaves of rings is.
* `AlgebraicGeometry.Space.isColimitSheafOfAffineChartSections`: a cocone of sheaves on the small
  étale site of an algebraic space is a colimit if its sections over the affine étale charts are.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.nonempty_isColimit_of_affineChartSections`: a cocone `c` of
  algebra sheaves over a filtered diagram is a colimit if, over every affine étale chart, every
  section of the vertex comes from a member, and two sections of a member with the same image in the
  vertex have the same image in a later member.

## References

* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 086Z](https://stacks.math.columbia.edu/tag/086Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v w u

namespace DCAG.SheafSectionsColimit

/-! ### Colimits of sheaves on a site are detected on sections -/

variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {K : GrothendieckTopology C} {J : Type u₃} [Category.{v₃} J]

/-- A cocone of sheaves on a site is a colimit if its sections over every object of the site are. -/
def isColimitOfSheafSections {Φ : J ⥤ Sheaf K A} (c : Cocone Φ)
    (h : ∀ U : Cᵒᵖ, IsColimit (((sheafSections K A).obj U).mapCocone c)) :
    IsColimit c :=
  isColimitOfReflects (sheafToPresheaf K A) (evaluationJointlyReflectsColimits _ h)

variable {C₀ : Type u₄} [Category.{v₄} C₀]

/-- A cocone of sheaves on a site is a colimit if its sections over the objects of a dense subsite
are. -/
def isColimitOfSheafSectionsDenseSubsite (J₀ : GrothendieckTopology C₀) (G : C₀ ⥤ C)
    [G.IsDenseSubsite J₀ K] {Φ : J ⥤ Sheaf K A} (c : Cocone Φ)
    (h : ∀ U : C₀, IsColimit (((sheafSections K A).obj (op (G.obj U))).mapCocone c)) :
    IsColimit c :=
  isColimitOfReflects (G.sheafPushforwardContinuous A J₀ K)
    (isColimitOfSheafSections _ fun U ↦ h U.unop)

end DCAG.SheafSectionsColimit

namespace AlgebraicGeometry.Space

/-! ### Sheaves on the small étale site are detected on the affine charts -/

/-- A cocone of sheaves on the small étale site of an algebraic space is a colimit if its sections
over the affine étale charts are. -/
def isColimitSheafOfAffineChartSections {A : Type u₂} [Category.{v₂} A]
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    {J : Type w} [Category.{v} J] {Φ : J ⥤ Sheaf (SmallEtale.topology B S hS F) A}
    (c : Cocone Φ)
    (h : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        IsColimit (((sheafSections (SmallEtale.topology B S hS F) A).obj (op U)).mapCocone c)) :
    IsColimit c :=
  have : (AffineEtale.inclusion B S hS F).IsDenseSubsite
      (AffineEtale.topology B S hS F) (SmallEtale.topology B S hS F) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).2
  DCAG.SheafSectionsColimit.isColimitOfSheafSectionsDenseSubsite
    (AffineEtale.topology B S hS F) (AffineEtale.inclusion B S hS F) c
    fun U ↦ h U.obj U.property

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace AlgebraSheaf

/-! ### Forgetting the algebra structure -/

/-- Forgetting the algebra structure reflects connected colimits. -/
instance reflectsColimitsOfShape_forget (J : Type w) [Category.{v} J] [IsConnected J] :
    ReflectsColimitsOfShape J
      (forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF) :
        AlgebraSheaf.{u, u} B S hS F hF ⥤ _) := by
  rw [← toUnder_comp_forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF)]
  infer_instance

/-- A cocone of algebra sheaves over a connected diagram is a colimit if the underlying cocone of
sheaves of rings is. -/
def isColimitOfIsColimitForget {J : Type w} [Category.{v} J] [IsConnected J]
    {Φ : J ⥤ AlgebraSheaf.{u, u} B S hS F hF} (c : Cocone Φ)
    (hc : IsColimit (forget.mapCocone c)) : IsColimit c :=
  isColimitOfReflects forget hc

/-- Forgetting the algebra structure preserves connected colimits. -/
instance preservesColimitsOfShape_forget (J : Type w) [Category.{v} J] [IsConnected J] :
    PreservesColimitsOfShape J
      (forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF) :
        AlgebraSheaf.{u, u} B S hS F hF ⥤ _) := by
  rw [← toUnder_comp_forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF)]
  infer_instance

/-- A cocone of algebra sheaves over a connected diagram is a colimit if and only if the underlying
cocone of sheaves of commutative rings is. -/
theorem nonempty_isColimit_forget_iff {J : Type w} [Category.{v} J] [IsConnected J]
    {Φ : J ⥤ AlgebraSheaf.{u, u} B S hS F hF} (c : Cocone Φ) :
    Nonempty (IsColimit c) ↔ Nonempty (IsColimit (forget.mapCocone c)) :=
  ⟨fun ⟨hc⟩ ↦ ⟨isColimitOfPreserves _ hc⟩,
    fun ⟨hc⟩ ↦ ⟨isColimitOfIsColimitForget c hc⟩⟩

/-! ### Sections over an étale chart -/

/-- The sections of an algebra sheaf over a fixed étale chart, as a functor on algebra sheaves. -/
def chartSectionsFunctor (U : SmallEtale B S hS F) :
    AlgebraSheaf.{u, u} B S hS F hF ⥤ CommRingCat.{u} :=
  forget ⋙ (sheafSections (SmallEtale.topology B S hS F) CommRingCat.{u}).obj (op U)

/-- The value of `chartSectionsFunctor U` at an algebra sheaf is its ring of sections over `U`. -/
@[simp]
theorem chartSectionsFunctor_obj (U : SmallEtale B S hS F) (A : AlgebraSheaf.{u, u} B S hS F hF) :
    (chartSectionsFunctor (hF := hF) U).obj A = A.right.obj.obj (op U) :=
  rfl

/-- The image under `chartSectionsFunctor U` of a morphism of algebra sheaves is its component at
`U`. -/
@[simp]
theorem chartSectionsFunctor_map (U : SmallEtale B S hS F)
    {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) :
    (chartSectionsFunctor (hF := hF) U).map f = f.right.hom.app (op U) :=
  rfl

/-! ### The sectionwise criteria -/

/-- A cocone of algebra sheaves over a connected diagram is a colimit if its sections over the
affine étale charts are. -/
def isColimitOfAffineChartSections {J : Type w} [Category.{v} J] [IsConnected J]
    {Φ : J ⥤ AlgebraSheaf.{u, u} B S hS F hF} (c : Cocone Φ)
    (h : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        IsColimit ((chartSectionsFunctor U).mapCocone c)) :
    IsColimit c :=
  isColimitOfIsColimitForget c
    (isColimitSheafOfAffineChartSections B S hS F hF _ h)

/-- A cocone `c` of algebra sheaves over a filtered diagram is a colimit if, over every affine étale
chart, every section of the vertex comes from a member, and two sections of a member with the same
image in the vertex have the same image in a later member. -/
theorem nonempty_isColimit_of_affineChartSections {J : Type w} [Category.{v} J] [IsFiltered J]
    {Φ : J ⥤ AlgebraSheaf.{u, u} B S hS F hF} (c : Cocone Φ)
    (hsurj : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        ∀ x : (chartSectionsFunctor U).obj c.pt,
          ∃ (k : J) (y : (chartSectionsFunctor U).obj (Φ.obj k)),
            (chartSectionsFunctor U).map (c.ι.app k) y = x)
    (hinj : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        ∀ (k : J) (x y : (chartSectionsFunctor U).obj (Φ.obj k)),
          (chartSectionsFunctor U).map (c.ι.app k) x = (chartSectionsFunctor U).map (c.ι.app k) y →
            ∃ (l : J) (f : k ⟶ l),
              (Φ ⋙ chartSectionsFunctor U).map f x = (Φ ⋙ chartSectionsFunctor U).map f y) :
    Nonempty (IsColimit c) :=
  let := IsFiltered.isConnected (C := J)
  ⟨isColimitOfAffineChartSections c fun U hU ↦
    DCAG.QuasiCompactColimit.isColimitOfJointlySurjective _ (hsurj U hU) (hinj U hU)⟩

/-- A cocone of algebra sheaves over a filtered diagram is a colimit if, over every affine étale
chart, its legs are injective and every section of the vertex comes from a member. -/
theorem nonempty_isColimit_of_affineChartSections_of_injective {J : Type w} [Category.{v} J]
    [IsFiltered J] {Φ : J ⥤ AlgebraSheaf.{u, u} B S hS F hF} (c : Cocone Φ)
    (hinj : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        ∀ k : J, Function.Injective ((chartSectionsFunctor U).map (c.ι.app k)))
    (hsurj : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        ∀ x : (chartSectionsFunctor U).obj c.pt,
          ∃ (k : J) (y : (chartSectionsFunctor U).obj (Φ.obj k)),
            (chartSectionsFunctor U).map (c.ι.app k) y = x) :
    Nonempty (IsColimit c) :=
  nonempty_isColimit_of_affineChartSections c hsurj fun U hU k _ _ h ↦
    ⟨k, 𝟙 k, hinj U hU k h ▸ rfl⟩

end AlgebraSheaf

end AlgebraicGeometry.Space

end
