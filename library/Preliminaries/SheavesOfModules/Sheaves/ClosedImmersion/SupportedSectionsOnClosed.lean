/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/SupportedSectionsOnClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import Preliminaries.SheavesOfModules.Support

/-!
# Sections with support in a closed set as a sheaf on this set

## Main definitions

* `ClosedImmersionSheaves.supportedSectionsFunctor`: the sheaf of sections with support in `Z` as a
  functor.
* `ClosedImmersionSheaves.factorToSupportedSections`: a morphism into `F` that is zero on stalks
  outside `Z` factors through the sections with support in `Z`.
* `ClosedImmersionSheaves.supportedSectionsOnClosedFunctor`: the sheaf of sections with support in
  `Z`, as a sheaf on `Z`.
* `ClosedImmersionSheaves.supportedSectionsOnClosedFunctorCompPushforwardIso`: the direct image
  of `supportedSectionsOnClosedFunctor` is the sheaf of sections with support in `Z`.
* `ClosedImmersionSheaves.closedInclusionPushforwardAdjunction`:
  the direct image from `Z` is left adjoint to the sheaf of sections with support in `Z`.

## Main results

* `ClosedImmersionSheaves.supportedSectionsSheaf_mem_closedInclusionPushforward_essImage`: the sheaf
  of sections with support in `Z` is a direct image from `Z`.
* `ClosedImmersionSheaves.closedInclusionPushforward_preservesColimits`: the direct image from `Z`
  commutes with colimits.

## References

* [Stacks Project, Tag 01AY](https://stacks.math.columbia.edu/tag/01AY)
* [Stacks Project, Tag 01AZ](https://stacks.math.columbia.edu/tag/01AZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open AlgebraicGeometry.SheafOfModules (supportedSectionsSheaf supportedSectionsSheafι
  supportedSectionsSheafι_app mem_supportedSections_iff)

universe u

namespace ClosedImmersionSheaves

/-- The inclusion of a closed subset. -/
noncomputable abbrev closedSubsetInclusion {X : TopCat.{u}} (Z : Set X) :
    TopCat.of Z ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- If a monomorphism of sheaves sends a section to one with germ zero at `x`, then the section has
germ zero at `x`. -/
private theorem germ_eq_zero_of_germ_app_eq_zero {X : TopCat.{u}}
    {A F : X.Sheaf AddCommGrpCat.{u}} (f : A ⟶ F) [Mono f] {U : (Opens X)ᵒᵖ}
    (s : A.presheaf.obj U) {x : X} (hx : x ∈ unop U)
    (h : F.presheaf.germ (unop U) x hx (f.hom.app U s) = 0) :
    A.presheaf.germ (unop U) x hx s = 0 := by
  apply (AddCommGrpCat.mono_iff_injective _).mp (Presheaf.stalk_mono_of_mono f x)
  rw [Presheaf.stalkFunctor_map_germ_apply, h]
  exact (map_zero _).symm

/-- The sheaf of sections with support in `Z` is a direct image from `Z`. -/
@[stacks 01AY "realization on Z"]
theorem supportedSectionsSheaf_mem_closedInclusionPushforward_essImage
    {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z) (F : X.Sheaf AddCommGrpCat.{u}) :
    (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).essImage
      (supportedSectionsSheaf Z F) := by
  apply (DCAG.ClosedImmersion.essImage_closedInclusionPushforward_iff_support_subset
    (closedSubsetInclusion Z) hZ.isClosedEmbedding_subtypeVal
    (supportedSectionsSheaf Z F)).2
  intro x hx
  by_contra hxZ
  apply hx
  apply AddCommGrpCat.isZero_of_iff_subsingleton.mpr
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  rcases (supportedSectionsSheaf Z F).presheaf.exists_germ_eq t with ⟨U, hxU, s, rfl⟩
  refine germ_eq_zero_of_germ_app_eq_zero (supportedSectionsSheafι Z F) s hxU ?_
  simpa [supportedSectionsSheafι_app] using
    (mem_supportedSections_iff Z F (op U) s.val).mp s.property x hxU
      (fun h ↦ hxZ ⟨⟨x, h⟩, rfl⟩)

/-- The sheaf of sections with support in `Z` as a functor. -/
@[implicit_reducible]
noncomputable def supportedSectionsFunctor {X : TopCat.{u}} (Z : Set X) :
    X.Sheaf AddCommGrpCat.{u} ⥤ X.Sheaf AddCommGrpCat.{u} where
  obj F := supportedSectionsSheaf Z F
  map {F G} f := ⟨{
    app := fun U ↦ AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun s ↦ ⟨f.hom.app U s.1, by
        intro x hx hxZ
        rw [← Presheaf.stalkFunctor_map_germ_apply, s.2 x hx hxZ]
        exact map_zero _⟩)
      (fun _ _ ↦ by ext; simp)
    naturality := fun _ _ i ↦ by
      ext s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (f.hom.naturality i) s.1 }⟩
  map_id F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    rfl
  map_comp f g := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    rfl

/-- The functor `supportedSectionsFunctor` on objects. -/
@[simp]
theorem supportedSectionsFunctor_obj {X : TopCat.{u}} (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    (supportedSectionsFunctor Z).obj F = supportedSectionsSheaf Z F :=
  rfl

/-- A morphism into `F` that is zero on stalks outside `Z` factors through the sections with support
in `Z`. -/
noncomputable def factorToSupportedSections {X : TopCat.{u}} (Z : Set X)
    {A F : X.Sheaf AddCommGrpCat.{u}} (f : A ⟶ F)
    (hf : ∀ (U : (Opens X)ᵒᵖ) (s : A.presheaf.obj U) (x : X)
      (hx : x ∈ unop U), x ∉ Z →
        F.presheaf.germ (unop U) x hx (f.hom.app U s) = 0) :
    A ⟶ supportedSectionsSheaf Z F := by
  refine ⟨{
    app := fun U ↦ AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun s ↦ ⟨f.hom.app U s, hf U s⟩)
      (fun _ _ ↦ by ext; simp)
    naturality := fun _ _ i ↦ by
      ext s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (f.hom.naturality i) s }⟩

/-- The sheaf of sections with support in `Z`, as a sheaf on `Z`. -/
@[implicit_reducible, stacks 01AY "realization on Z"]
noncomputable def supportedSectionsOnClosedFunctor {X : TopCat.{u}}
    (Z : Set X) (hZ : IsClosed Z) :
    X.Sheaf AddCommGrpCat.{u} ⥤ (TopCat.of Z).Sheaf AddCommGrpCat.{u} := by
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Full :=
    closedInclusion_pushforward_full _ _ _ hZ.isClosedEmbedding_subtypeVal
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Faithful :=
    closedInclusion_pushforward_faithful _ _ _ hZ.isClosedEmbedding_subtypeVal
  exact Functor.essImage.liftFunctor (supportedSectionsFunctor Z)
    (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z))
    (supportedSectionsSheaf_mem_closedInclusionPushforward_essImage Z hZ)

/-- The direct image of `supportedSectionsOnClosedFunctor` is the sheaf of sections with support in
`Z`. -/
@[stacks 01AY "realization on Z"]
noncomputable def supportedSectionsOnClosedFunctorCompPushforwardIso
    {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z) :
    supportedSectionsOnClosedFunctor Z hZ ⋙
        closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z) ≅
      supportedSectionsFunctor Z := by
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Full :=
    closedInclusion_pushforward_full _ _ _ hZ.isClosedEmbedding_subtypeVal
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Faithful :=
    closedInclusion_pushforward_faithful _ _ _ hZ.isClosedEmbedding_subtypeVal
  exact Functor.essImage.liftFunctorCompIso
    (G := supportedSectionsFunctor Z)
    (F := closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z))
    (supportedSectionsSheaf_mem_closedInclusionPushforward_essImage Z hZ)

/-- A morphism from a direct image from `Z` into `B` factors through the sections with support in
`Z`. -/
noncomputable def factorClosedInclusionPushforward {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z)
    {A : (TopCat.of Z).Sheaf AddCommGrpCat.{u}} {B : X.Sheaf AddCommGrpCat.{u}}
    (f : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).obj A ⟶ B) :
    (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).obj A ⟶
      supportedSectionsSheaf Z B :=
  factorToSupportedSections Z f fun U s x hx hxZ ↦ by
    have hs : ((closedInclusionPushforward (TopCat.of Z) X
        (closedSubsetInclusion Z)).obj A).presheaf.germ (unop U) x hx s = 0 :=
      (AddCommGrpCat.isZero_iff_subsingleton.mp
        (closedInclusion_pushforward_stalk_isZero_of_not_mem_range
          (TopCat.of Z) X (closedSubsetInclusion Z)
          hZ.isClosedEmbedding_subtypeVal A x (by simpa using hxZ))).elim _ _
    rw [← Presheaf.stalkFunctor_map_germ_apply (unop U) x hx f.hom s, hs]
    exact map_zero _

/-- The composition of `factorClosedInclusionPushforward` with the inclusion is the given
morphism. -/
@[simp]
theorem factorClosedInclusionPushforward_comp {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z)
    {A : (TopCat.of Z).Sheaf AddCommGrpCat.{u}} {B : X.Sheaf AddCommGrpCat.{u}}
    (f : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).obj A ⟶ B) :
    factorClosedInclusionPushforward Z hZ f ≫ supportedSectionsSheafι Z B = f :=
  CategoryTheory.Sheaf.hom_ext (by ext U s; rfl)

/-- The morphisms from the direct image of `A` into `B` are those from `A` into the sheaf of
sections of `B` with support in `Z`. -/
noncomputable def closedInclusionPushforwardHomEquiv {X : TopCat.{u}} (Z : Set X)
    (hZ : IsClosed Z) (A : (TopCat.of Z).Sheaf AddCommGrpCat.{u})
    (B : X.Sheaf AddCommGrpCat.{u}) :
    ((closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).obj A ⟶ B) ≃
      (A ⟶ (supportedSectionsOnClosedFunctor Z hZ).obj B) :=
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Full :=
    closedInclusion_pushforward_full _ _ _ hZ.isClosedEmbedding_subtypeVal
  letI : (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).Faithful :=
    closedInclusion_pushforward_faithful _ _ _ hZ.isClosedEmbedding_subtypeVal
  (Functor.FullyFaithful.ofFullyFaithful
    (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z))).homEquiv.trans
      (((supportedSectionsOnClosedFunctorCompPushforwardIso Z hZ).app B).homToEquiv.trans
        { toFun g := g ≫ supportedSectionsSheafι Z B
          invFun f := factorClosedInclusionPushforward Z hZ f
          left_inv _ := (cancel_mono (supportedSectionsSheafι Z B)).mp
            (factorClosedInclusionPushforward_comp Z hZ _)
          right_inv f := factorClosedInclusionPushforward_comp Z hZ f }) |>.symm

/-- The value of the inverse of `closedInclusionPushforwardHomEquiv`. -/
theorem closedInclusionPushforwardHomEquiv_symm_apply {X : TopCat.{u}} (Z : Set X)
    (hZ : IsClosed Z) (A : (TopCat.of Z).Sheaf AddCommGrpCat.{u}) (B : X.Sheaf AddCommGrpCat.{u})
    (g : A ⟶ (supportedSectionsOnClosedFunctor Z hZ).obj B) :
    (closedInclusionPushforwardHomEquiv Z hZ A B).symm g =
      (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)).map g ≫
        (supportedSectionsOnClosedFunctorCompPushforwardIso Z hZ).hom.app B ≫
          supportedSectionsSheafι Z B := by
  simp only [closedInclusionPushforwardHomEquiv, Equiv.symm_symm, Equiv.trans_apply,
    Functor.FullyFaithful.homEquiv_apply, Iso.homToEquiv_apply, Equiv.coe_fn_mk, Iso.app_hom,
    Category.assoc]

/-- The inclusion of the sections with support in `Z` is natural. -/
theorem supportedSectionsFunctor_map_ι {X : TopCat.{u}} (Z : Set X)
    {B B' : X.Sheaf AddCommGrpCat.{u}} (g : B ⟶ B') :
    (supportedSectionsFunctor Z).map g ≫ supportedSectionsSheafι Z B' =
      supportedSectionsSheafι Z B ≫ g :=
  CategoryTheory.Sheaf.hom_ext (by ext U s; rfl)

/-- The direct image from `Z` is left adjoint to the sheaf of sections with support in `Z`. -/
@[stacks 01AZ "adjunction"]
noncomputable def closedInclusionPushforwardAdjunction
    {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z) :
    closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z) ⊣
      supportedSectionsOnClosedFunctor Z hZ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := closedInclusionPushforwardHomEquiv Z hZ
      homEquiv_naturality_left_symm f g := by
        rw [closedInclusionPushforwardHomEquiv_symm_apply,
          closedInclusionPushforwardHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right {A B B'} f g := by
        refine ((closedInclusionPushforwardHomEquiv Z hZ A B').symm_apply_eq.mp ?_).symm
        have h := (supportedSectionsOnClosedFunctorCompPushforwardIso Z hZ).hom.naturality_assoc g
          (supportedSectionsSheafι Z B')
        rw [supportedSectionsFunctor_map_ι] at h
        have hf := (closedInclusionPushforwardHomEquiv Z hZ A B).symm_apply_apply f
        rw [closedInclusionPushforwardHomEquiv_symm_apply] at hf ⊢
        rw [Functor.map_comp, Category.assoc]
        refine (congrArg (_ ≫ ·) h).trans (Eq.trans ?_ (congrArg (· ≫ g) hf))
        simp only [Category.assoc] }

/-- The direct image from `Z` commutes with colimits. -/
@[stacks 01AZ "colimits"]
theorem closedInclusionPushforward_preservesColimits
    {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z) :
    PreservesColimits
      (closedInclusionPushforward (TopCat.of Z) X (closedSubsetInclusion Z)) :=
  (closedInclusionPushforwardAdjunction
    Z hZ).leftAdjoint_preservesColimits

end ClosedImmersionSheaves

end
