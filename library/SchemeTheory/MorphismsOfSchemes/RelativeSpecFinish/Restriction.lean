/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecFinish/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.RestrictionExact.MateFree

/-!
# Restriction of modules over a sheaf of rings to an open subscheme

Let `V` be an open of a scheme `S` and `A` a sheaf of rings on `S`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohRestriction.restrictOver`: restriction of `A`-modules to `V`.
* `DCAG.AlgebraicGeometry.AffineQcohRestriction.restrictOverAdjunction`: it is left adjoint to a
  direct image.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohRestriction.restrictPushforwardRing_eq`: for a morphism `f : X ⟶
  S`, the restriction of `f_* 𝒪_X` to `V` is the direct image of the structure sheaf of `f⁻¹(V)`.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG

/-! ### A generality about full subcategories -/

namespace CategoryTheory

end CategoryTheory

namespace AlgebraicGeometry.AffineQcohRestriction

open DCAG.AlgebraicGeometry.AffineQcohPushforward

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-! ### The restriction functor on sheaves over an open subscheme -/

/-- The functor that sends an open of the open subscheme `V` to the corresponding open of `S`. -/
public abbrev opensImageFunctor : Opens (V : S.Opens) ⥤ Opens S :=
  Topology.IsOpenEmbedding.functor V.ι.isOpenEmbedding

/-- The restriction of a sheaf of rings to an open subscheme. -/
public abbrev restrictRing (A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}) :
    Sheaf (Opens.grothendieckTopology (V : S.Opens)) RingCat.{u} :=
  ((opensImageFunctor V).sheafPushforwardContinuous RingCat.{u} _ _).obj A

/-- Restriction of `A`-modules to an open subscheme. -/
public def restrictOver (A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}) :
    SheafOfModules.{u} A ⥤ SheafOfModules.{u} (restrictRing V A) :=
  SheafOfModules.pushforward.{u} (𝟙 (restrictRing V A))

/-- The morphism from `A` to the direct image of its restriction to `V`, given by restriction of
sections. -/
public def toPushforwardRestrictRing (A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}) :
    A ⟶ ((Opens.map V.ι.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology (V : S.Opens))).obj
      (restrictRing V A) :=
  ⟨{ app W := A.obj.map (V.ι.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op
     naturality U W i := by
       change A.obj.map i ≫ A.obj.map _ = A.obj.map _ ≫ A.obj.map _
       rw [← A.obj.map_comp, ← A.obj.map_comp]
       exact congrArg A.obj.map (Subsingleton.elim _ _) }⟩

/-- Restriction of `A`-modules to an open subscheme is left adjoint to a direct image. -/
public def restrictOverAdjunction (A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}) :
    restrictOver V A ⊣ SheafOfModules.pushforward.{u} (toPushforwardRestrictRing V A) := by
  refine SheafOfModules.pushforwardPushforwardAdj
    (by exact V.ι.isOpenEmbedding.isOpenMap.adjunction) (𝟙 (restrictRing V A)) _ ?_ ?_
  · refine CategoryTheory.NatTrans.ext (funext fun W => ?_)
    exact (Category.comp_id _).symm
  · refine CategoryTheory.NatTrans.ext (funext fun W => ?_)
    refine Eq.trans ?_ ((restrictRing V A).obj.map_id W)
    change (𝟙 _) ≫ A.obj.map _ ≫ A.obj.map _ = _
    rw [Category.id_comp, ← A.obj.map_comp]
    exact congrArg A.obj.map (Subsingleton.elim _ _)

/-! ### The two composite site functors agree -/

/-- The restriction of `f : X ⟶ S` over an open `V` of `S`. -/
public abbrev resPreimage : (f ⁻¹ᵁ V).toScheme ⟶ (V : S.Opens).toScheme :=
  f.resLE V (f ⁻¹ᵁ V) le_rfl

/-- For an open `W` of `V`, the preimage under `f` of `W` as an open of `S` is the preimage under
the restriction of `f`, as an open of `X`. -/
public theorem preimage_image_eq_image_resLE_preimage (W : Opens (V : S.Opens)) :
    f ⁻¹ᵁ (V.ι ''ᵁ W) = (f ⁻¹ᵁ V).ι ''ᵁ ((resPreimage f V) ⁻¹ᵁ W) := by
  rw [Scheme.Hom.resLE_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr ((Opens.map f.base).monotone (V.ι_image_le W))).symm

/-- The statement of `preimage_image_eq_image_resLE_preimage` as an equality of functors. -/
public theorem restrictOpensFunctor_comp_eq :
    opensImageFunctor V ⋙ Opens.map f.base =
      Opens.map (resPreimage f V).base ⋙ opensImageFunctor (f ⁻¹ᵁ V) :=
  CategoryTheory.Functor.ext (preimage_image_eq_image_resLE_preimage f V)
    fun _ _ _ => Subsingleton.elim _ _

/-- The restriction of `f_* 𝒪_X` to an open `V` of `S` is the direct image of the structure sheaf of
`f⁻¹(V)` under the restriction of `f`. -/
public theorem restrictPushforwardRing_eq :
    restrictRing V (pushforwardRing f.base X.ringCatSheaf) =
      pushforwardRing (resPreimage f V).base (f ⁻¹ᵁ V).toScheme.ringCatSheaf :=
  ObjectProperty.FullSubcategory.ext
    (congrArg (fun G : Opens (V : S.Opens) ⥤ Opens X => G.op ⋙ X.ringCatSheaf.obj)
      (restrictOpensFunctor_comp_eq f V))

/-! ### The restricted quasi-inverse exists -/

/-- The direct image of modules under the restriction of `f` over `V`, to modules over the direct
image of the structure sheaf, is a right adjoint. -/
public instance isRightAdjoint_pushforwardModules_resLE :
    (pushforwardModules.{u} (resPreimage f V).base
      (f ⁻¹ᵁ V).toScheme.ringCatSheaf).IsRightAdjoint :=
  AffineQcohEquivalence.isRightAdjoint_pushforwardModules (resPreimage f V)

end AlgebraicGeometry.AffineQcohRestriction

end DCAG

end

end
