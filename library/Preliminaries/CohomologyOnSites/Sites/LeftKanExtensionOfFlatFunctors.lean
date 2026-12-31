/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/ZariskiSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Left Kan extension along a flat functor

Let `F : C ⥤ D` be a representably flat functor. The left Kan extension of presheaves along `F` is
left exact, for categories whose objects and morphisms have independent universes. Mathlib has this
for small categories. So the inverse image of sheaves of abelian groups along a continuous map is
left exact in every universe that contains the spaces.

## Main results

* `DCAG.Topology.lan_preservesFiniteLimits_of_flat`: the left Kan extension along a flat functor is
  left exact.
* `DCAG.Topology.preservesFiniteLimits_sheafPullbackOpensMap`: the inverse image of sheaves of
  abelian groups along a continuous map is left exact.

## References

* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Topology

universe t s

/-- The left Kan extension along `F`, evaluated at an object `X`, is the colimit over the category
of objects of the source over `X`, naturally in the functor. -/
noncomputable def lanCompEvaluationIsoColim.{s₁, s₂, s₃, x₁, x₂, x₃}
    {A : Type x₁} [Category.{s₁} A] {D : Type x₂} [Category.{s₂} D]
    (E : Type x₃) [Category.{s₃} E] (F : A ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents
    (fun G ↦ F.leftKanExtensionObjIsoColimit G X)
    (fun {G₁ G₂} φ ↦ by
      apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit G₁ X).hom_ext
      intro T
      simp [Functor.lan])

/-- The left Kan extension of presheaves along a representably flat functor is left exact. -/
@[sga "4 I 5.2" "special case", sga "4 I 5.4" "more general", sga "4 I 5.8.3" "special case"]
theorem lan_preservesFiniteLimits_of_flat
    {C D E : Type*} [Category* C] [Category* D] [Category.{t} E]
    {FE : E → E → Type*} {CE : E → Type t}
    [∀ X Y, FunLike (FE X Y) (CE X) (CE Y)] [ConcreteCategory.{t} E FE]
    [HasLimits E] [HasColimits E] [ReflectsLimits (forget E)]
    [PreservesLimits (forget E)]
    (F : C ⥤ D)
    (hPres : ∀ X : Dᵒᵖ, PreservesColimitsOfShape (CostructuredArrow F.op X) (forget E))
    [RepresentablyFlat F]
    [∀ X : Dᵒᵖ, Small.{t} (CostructuredArrow F.op X)]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op X) E] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ E) ⥤ (Dᵒᵖ ⥤ E)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{t}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro X
  have : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F X.unop)
  have := hPres X
  exact preservesLimitsOfShape_of_natIso (lanCompEvaluationIsoColim E F.op X).symm

variable {X Y : TopCat.{s}} (g : X ⟶ Y) [UnivLE.{s, t}]

/-- The left Kan extension of presheaves of abelian groups along the map of open sets of a
continuous map is left exact. -/
theorem preservesFiniteLimits_opensMapOpLan :
    PreservesFiniteLimits ((Opens.map g).op.lan :
      ((Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{t}) ⥤ ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{t})) := by
  have : PreservesFilteredColimitsOfSize.{s, s} (forget AddCommGrpCat.{t}) :=
    preservesFilteredColimitsOfSize_of_univLE.{t, t, s, s} _
  refine DCAG.Topology.lan_preservesFiniteLimits_of_flat (Opens.map g) (fun Z ↦ ?_)
  have : IsFiltered (CostructuredArrow (Opens.map g).op Z) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (Opens.map g) (Opposite.unop Z))
  infer_instance

/-- The inverse image of sheaves of abelian groups along a continuous map is left exact. -/
theorem preservesFiniteLimits_sheafPullbackOpensMap
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{t}]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t}] :
    PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{t}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) :=
  have := preservesFiniteLimits_opensMapOpLan.{t} g
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

end DCAG.Topology

end
