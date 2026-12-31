/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByZeroClosedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward

/-!
# Extension by zero and pushforward along a closed embedding

Let `f : Z ⟶ X` be a morphism of ringed spaces that is a closed embedding of spaces, `U` an open
subset of `X` and `V = f⁻¹(U)`. Write `j_!` and `j^*` for the extension by zero and the
restriction.

## Main definitions

* `ExtensionByZeroModules.modulePushforwardExtensionRestrictionIso`: the natural isomorphism
  `f_*(j_{V!} j_V^* M) ≅ j_{U!} j_U^* (f_* M)`.

## References

* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.Cohomology.ExtensionByZeroBaseChange

universe u

namespace ExtensionByZeroModules

variable {Z X : RingedSpace.{u, u}} (f : Z ⟶ X)
  (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base))

include hf

/-- The canonical map `(f_* G)_{f(z)} ⟶ G_z` is an isomorphism for a closed embedding `f`. -/
theorem isIso_stalkPushforward_modulePushforward (G : SheafOfModules.{u} (structureSheafRing Z))
    (z : Z.carrier) :
    IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f.hom.base
      ((toAb (structureSheafRing Z)).obj G) z) :=
  TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u}
    hf.isInducing _ z

/-- The stalk of `f_* G` at a point outside the image of a closed embedding `f` is zero. -/
theorem isZero_stalk_modulePushforward_of_notMem_range
    (G : SheafOfModules.{u} (structureSheafRing Z)) (x : X.carrier)
    (hx : x ∉ Set.range (ConcreteCategory.hom f.hom.base)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((toAb (structureSheafRing X)).obj ((modulePushforward f).obj G))) :=
  IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange f.hom.base G.isSheaf hf x
      hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-- Let `φ` be a morphism of sheaves of modules on `Z` that is an isomorphism on the stalks at all
points over `x`. Then `f_* φ` is an isomorphism on the stalks at `x`. -/
theorem isIso_stalk_modulePushforward_map {M N : SheafOfModules.{u} (structureSheafRing Z)}
    (φ : M ⟶ N) (x : X.carrier)
    (h : ∀ z : Z.carrier, f.hom.base z = x →
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
        ((toAb (structureSheafRing Z)).map φ))) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toAb (structureSheafRing X)).map ((modulePushforward f).map φ))) := by
  by_cases hx : x ∈ Set.range (ConcreteCategory.hom f.hom.base)
  · obtain ⟨z, rfl⟩ := hx
    have hM := isIso_stalkPushforward_modulePushforward f hf M z
    have hN := isIso_stalkPushforward_modulePushforward f hf N z
    have hsq := TopCat.Presheaf.stalkPushforward_naturality f.hom.base
      ((toAb (structureSheafRing Z)).map φ) z
    have hc := @IsIso.comp_isIso _ _ _ _ _ _ _ hM (h z rfl)
    rw [hsq] at hc
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hN hc
  · exact (isZero_stalk_modulePushforward_of_notMem_range f hf M x hx).isIso
      (isZero_stalk_modulePushforward_of_notMem_range f hf N x hx) _

variable (U : Opens X.carrier) (V : Opens Z.carrier)
  (hUV : (Opens.map f.hom.base).obj U = V)

include hUV

/-- The stalks of `f_*(j_{V!} N)` at the points outside `U` are zero. -/
theorem isZero_stalk_modulePushforward_jShriek
    (N : SheafOfModules.{u} (resRing V (structureSheafRing Z))) (x : X.carrier) (hx : x ∉ U) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((toAb (structureSheafRing X)).obj
        ((modulePushforward f).obj ((jShriek V (structureSheafRing Z)).obj N)))) := by
  by_cases hr : x ∈ Set.range (ConcreteCategory.hom f.hom.base)
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ∉ V := fun hz ↦ hx (by rw [← hUV] at hz; exact hz)
    exact (isZero_stalk_jShriek V (structureSheafRing Z) N z hz).of_iso
      (@asIso _ _ _ _ _ (isIso_stalkPushforward_modulePushforward f hf
        ((jShriek V (structureSheafRing Z)).obj N) z))
  · exact isZero_stalk_modulePushforward_of_notMem_range f hf _ x hr

/-- The counit of `j_{U!} ⊣ j_U^*` at `f_*(j_{V!} j_V^* M)`, natural in `M`. -/
def modulePushforwardExtensionRestrictionCounit :
    (jStar V (structureSheafRing Z) ⋙ jShriek V (structureSheafRing Z) ⋙ modulePushforward f) ⋙
        jStar U (structureSheafRing X) ⋙ jShriek U (structureSheafRing X) ⟶
      jStar V (structureSheafRing Z) ⋙ jShriek V (structureSheafRing Z) ⋙ modulePushforward f :=
  Functor.whiskerLeft _ (jShriekAdjunction U (structureSheafRing X)).counit

/-- The image under `j_{U!} j_U^* f_*` of the counit of `j_{V!} ⊣ j_V^*`. -/
def extensionRestrictionModulePushforwardCounit :
    (jStar V (structureSheafRing Z) ⋙ jShriek V (structureSheafRing Z)) ⋙
        modulePushforward f ⋙ jStar U (structureSheafRing X) ⋙ jShriek U (structureSheafRing X) ⟶
      𝟭 _ ⋙ modulePushforward f ⋙ jStar U (structureSheafRing X) ⋙
        jShriek U (structureSheafRing X) :=
  Functor.whiskerRight (jShriekAdjunction V (structureSheafRing Z)).counit _

/-- The counit of `j_{U!} ⊣ j_U^*` at `f_*(j_{V!} j_V^* M)` is an isomorphism. -/
theorem isIso_modulePushforwardExtensionRestrictionCounit :
    IsIso (modulePushforwardExtensionRestrictionCounit f U V) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M ↦ ?_
  exact counit_isIso_of_stalk_isZero U (structureSheafRing X) _
    fun x hx ↦ isZero_stalk_modulePushforward_jShriek f hf U V hUV _ x hx

/-- The image under `j_{U!} j_U^* f_*` of the counit of `j_{V!} ⊣ j_V^*` is an isomorphism. -/
theorem isIso_extensionRestrictionModulePushforwardCounit :
    IsIso (extensionRestrictionModulePushforwardCounit f U V) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M ↦ ?_
  have h : IsIso ((jStar U (structureSheafRing X)).map ((modulePushforward f).map
      ((jShriekAdjunction V (structureSheafRing Z)).counit.app M))) := by
    refine isIso_jStar_map_of_stalk_isIso (structureSheafRing X) U _ fun x hx ↦ ?_
    refine isIso_stalk_modulePushforward_map f hf _ x fun z hz ↦ ?_
    subst hz
    exact isIso_stalk_of_isIso_jStar_map (structureSheafRing Z) V _
      (isIso_jStar_map_counit (structureSheafRing Z) V M) z (by rw [← hUV]; exact hx)
  exact Functor.map_isIso (jShriek U (structureSheafRing X)) _

/-- The natural isomorphism `f_*(j_{V!} j_V^* M) ≅ j_{U!} j_U^* (f_* M)` for a closed embedding `f :
Z ⟶ X`, an open subset `U` of `X` and `V = f⁻¹(U)`. -/
def modulePushforwardExtensionRestrictionIso :
    jStar V (structureSheafRing Z) ⋙ jShriek V (structureSheafRing Z) ⋙ modulePushforward f ≅
      modulePushforward f ⋙ jStar U (structureSheafRing X) ⋙ jShriek U (structureSheafRing X) :=
  have := isIso_modulePushforwardExtensionRestrictionCounit f hf U V hUV
  have := isIso_extensionRestrictionModulePushforwardCounit f hf U V hUV
  (asIso (modulePushforwardExtensionRestrictionCounit f U V)).symm ≪≫
    asIso (extensionRestrictionModulePushforwardCounit f U V)

end ExtensionByZeroModules
