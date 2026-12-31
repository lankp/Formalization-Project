/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/InverseImageIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# The inverse image of the structure sheaf along an open immersion

For an open immersion `j : U ⟶ T`, the map `j⁻¹𝒪_T ⟶ 𝒪_U` is an isomorphism.  The functor
`W ↦ j(W)` on opens gives a second left adjoint of the direct image, whose values are known on
sections, and left adjoints are unique.

## Main definitions

* `AlgebraicGeometry.naiveInverseImageAdjunction`: the adjunction between
  `Topology.IsOpenEmbedding.sheafPullback` and the direct image.
* `AlgebraicGeometry.naiveInverseImageStructureMap`: the map to `𝒪_U` for this second inverse image.

## Main results

* `AlgebraicGeometry.isIso_inverseImageStructureMap_of_isOpenImmersion`: the map `j⁻¹𝒪_T ⟶ 𝒪_U` is
  an isomorphism.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D]

/-- For two left adjoints `F` and `F'` of `G`, the adjunct `F x ⟶ y` of a morphism `x ⟶ G y` is the
isomorphism `F x ≅ F' x` followed by its adjunct `F' x ⟶ y`. -/
theorem homEquiv_symm_eq_leftAdjointUniq_comp {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) {x : C} {y : D} (k : x ⟶ G.obj y) :
    (adj1.homEquiv x y).symm k =
      (leftAdjointUniq adj1 adj2).hom.app x ≫ (adj2.homEquiv x y).symm k := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    ← leftAdjointUniq_hom_app_counit adj1 adj2, ← Category.assoc,
    (leftAdjointUniq adj1 adj2).hom.naturality k, Category.assoc]

/-- The adjunct of `k : x ⟶ G y` is an isomorphism if `F k` and the counit at `y` are. -/
theorem isIso_homEquiv_symm_of_isIso_map {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {x : C} {y : D} (k : x ⟶ G.obj y) [IsIso (F.map k)] [IsIso (adj.counit.app y)] :
    IsIso ((adj.homEquiv x y).symm k) := by
  rw [Adjunction.homEquiv_counit]
  infer_instance

/-- If the adjunct of a morphism for one left adjoint of `G` is an isomorphism, so is its adjunct
for every other. -/
theorem isIso_homEquiv_symm_of_isIso {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) {x : C} {y : D} (k : x ⟶ G.obj y)
    [IsIso ((adj2.homEquiv x y).symm k)] : IsIso ((adj1.homEquiv x y).symm k) := by
  rw [homEquiv_symm_eq_leftAdjointUniq_comp adj1 adj2 k]
  infer_instance

end CategoryTheory.Adjunction

namespace TopCat.Sheaf

/-- A morphism of sheaves of commutative rings on a space is an isomorphism if it is one on sections
over every open. -/
theorem isIso_of_isIso_app {X : TopCat.{u}} {F G : TopCat.Sheaf CommRingCat.{u} X}
    (φ : F ⟶ G) (h : ∀ W : Opens X, IsIso (φ.hom.app (op W))) : IsIso φ :=
  have _hall : ∀ W : (Opens X)ᵒᵖ, IsIso (φ.hom.app W) := fun W ↦ W.rec fun W ↦ h W
  have _hval : IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat.{u}).map φ) :=
    NatIso.isIso_of_isIso_app φ.hom
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X)
    CommRingCat.{u}).isIso_of_isIso_map φ

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

/-- For an open embedding `f`, the unit `W ⟶ f⁻¹(f(W))` is an isomorphism. -/
theorem isIso_isOpenMap_adjunction_unit_app {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : Topology.IsOpenEmbedding f) (W : Opens X) :
    IsIso (hf.isOpenMap.adjunction.unit.app W) :=
  have h : (Opens.map f).obj (hf.isOpenMap.functor.obj W) = W :=
    Opens.ext (by simpa using Set.preimage_image_eq (W : Set X) hf.injective)
  ⟨homOfLE h.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Topology.IsOpenEmbedding

namespace AlgebraicGeometry

variable {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]

/-- The functor `P ↦ (W ↦ P(j(W)))` on sheaves of commutative rings is left adjoint to the direct
image along an open immersion `j`. -/
noncomputable def naiveInverseImageAdjunction :
    j.isOpenEmbedding.sheafPullback CommRingCat.{u} ⊣
      TopCat.Sheaf.pushforward CommRingCat.{u} j.base :=
  have := j.isOpenEmbedding.functor_isContinuous
  Adjunction.sheafPushforwardContinuous (E := CommRingCat.{u})
    j.isOpenEmbedding.isOpenMap.adjunction (Opens.grothendieckTopology U)
    (Opens.grothendieckTopology T)

/-- The counit of `naiveInverseImageAdjunction` on sections over `W` is the map of the sheaf given
by `W ⟶ j⁻¹(j(W))`. -/
theorem naiveInverseImageAdjunction_counit_app_hom_app
    (P : TopCat.Sheaf CommRingCat.{u} U) (W : U.Opens) :
    ((naiveInverseImageAdjunction j).counit.app P).hom.app (op W) =
      P.obj.map (j.isOpenEmbedding.isOpenMap.adjunction.unit.app W).op :=
  rfl

/-- The counit of `naiveInverseImageAdjunction` is an isomorphism. -/
instance isIso_naiveInverseImageAdjunction_counit_app
    (P : TopCat.Sheaf CommRingCat.{u} U) :
    IsIso ((naiveInverseImageAdjunction j).counit.app P) := by
  refine TopCat.Sheaf.isIso_of_isIso_app _ fun W ↦ ?_
  have _h := j.isOpenEmbedding.isIso_isOpenMap_adjunction_unit_app W
  exact (inferInstance :
    IsIso (P.obj.map (j.isOpenEmbedding.isOpenMap.adjunction.unit.app W).op))

/-- The map `𝒪_T ⟶ j_*𝒪_U` of an open immersion, as a morphism of sheaves of commutative rings. -/
noncomputable abbrev comorphismSheafHom :
    T.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} j.base).obj U.sheaf :=
  ⟨j.c⟩

/-- The restriction of `𝒪_T ⟶ j_*𝒪_U` to `U` is an isomorphism. -/
instance isIso_sheafPullback_map_comorphismSheafHom :
    IsIso ((j.isOpenEmbedding.sheafPullback CommRingCat.{u}).map (comorphismSheafHom j)) := by
  refine TopCat.Sheaf.isIso_of_isIso_app _ fun W ↦ ?_
  exact (inferInstance : IsIso (j.c.app (op (j ''ᵁ W))))

/-- The map `𝒪_T|_U ⟶ 𝒪_U` attached to an open immersion by `naiveInverseImageAdjunction`. -/
noncomputable def naiveInverseImageStructureMap :
    (j.isOpenEmbedding.sheafPullback CommRingCat.{u}).obj T.sheaf ⟶ U.sheaf :=
  ((naiveInverseImageAdjunction j).homEquiv T.sheaf U.sheaf).symm (comorphismSheafHom j)

/-- The map `𝒪_T|_U ⟶ 𝒪_U` is an isomorphism. -/
instance isIso_naiveInverseImageStructureMap :
    IsIso (naiveInverseImageStructureMap j) :=
  Adjunction.isIso_homEquiv_symm_of_isIso_map (naiveInverseImageAdjunction j) _

/-- The map `𝒪_T|_U ⟶ 𝒪_U` on sections over `W` is the isomorphism `Γ(T, j(W)) ≅ Γ(U, W)`. -/
theorem naiveInverseImageStructureMap_app (W : U.Opens) :
    (naiveInverseImageStructureMap j).hom.app (op W) = (j.appIso W).hom := by
  have h1 : (naiveInverseImageStructureMap j).hom.app (op W) =
      j.c.app (op (j ''ᵁ W)) ≫
        U.presheaf.map (j.isOpenEmbedding.isOpenMap.adjunction.unit.app W).op := by
    refine Eq.trans (congrArg (fun k : (j.isOpenEmbedding.sheafPullback CommRingCat.{u}).obj
        T.sheaf ⟶ U.sheaf ↦ k.hom.app (op W))
      (Adjunction.homEquiv_counit (naiveInverseImageAdjunction j) T.sheaf U.sheaf
        (comorphismSheafHom j))) ?_
    exact congrArg (fun k ↦ j.c.app (op (j ''ᵁ W)) ≫ k)
      (naiveInverseImageAdjunction_counit_app_hom_app j U.sheaf W)
  have h2 : (j.appIso W).hom = j.c.app (op (j ''ᵁ W)) ≫
      U.presheaf.map (eqToHom (j.preimage_image_eq W).symm).op := j.appIso_hom W
  rw [h1, h2]
  exact congrArg (fun i : W ⟶ j ⁻¹ᵁ (j ''ᵁ W) ↦
    j.c.app (op (j ''ᵁ W)) ≫ U.presheaf.map i.op) (Subsingleton.elim _ _)

/-- The isomorphism `Γ(U, W) ≅ Γ(T, j(W))` followed by the map `𝒪_T|_U ⟶ 𝒪_U` is the identity. -/
theorem appIso_inv_comp_naiveInverseImageStructureMap_app (W : U.Opens) :
    (j.appIso W).inv ≫ (naiveInverseImageStructureMap j).hom.app (op W) = 𝟙 Γ(U, W) :=
  Eq.trans (congrArg (fun k ↦ (j.appIso W).inv ≫ k)
    (naiveInverseImageStructureMap_app j W)) (j.appIso W).inv_hom_id

/-- The map `j⁻¹𝒪_T ⟶ 𝒪_U` of an open immersion is an isomorphism. -/
instance isIso_inverseImageStructureMap_of_isOpenImmersion :
    IsIso (inverseImageStructureMap j) :=
  have _h : IsIso (((naiveInverseImageAdjunction j).homEquiv T.sheaf U.sheaf).symm
      (comorphismSheafHom j)) := isIso_naiveInverseImageStructureMap j
  Adjunction.isIso_homEquiv_symm_of_isIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} j.base)
    (naiveInverseImageAdjunction j) _

end AlgebraicGeometry
