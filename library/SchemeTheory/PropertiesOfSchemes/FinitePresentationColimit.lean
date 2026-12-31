/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/FinitePresentationColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import Preliminaries.SheavesOfModules.Colimits
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationBiproduct
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension

/-!
# Quasi-coherent modules as colimits of finitely presented modules

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.FinitePresentationOver`: the category of finitely presented
  modules with a morphism to `F`.
* `AlgebraicGeometry.Scheme.Modules.stalkAbelianFunctor`: the stalk at a point, as a functor to
  abelian groups.

## Main results

* `AlgebraicGeometry.exists_filtered_diagram_of_isFinitePresentation`: a quasi-coherent module on a
  quasi-compact and quasi-separated scheme is a filtered colimit of finitely presented modules
  ([Stacks, Tag 01PJ]).
* `AlgebraicGeometry.exists_directed_system_of_isFinitePresentation`: it is a directed colimit of
  finitely presented modules ([Stacks, Tag 01PK]).

## References

* [Stacks Project, Tag 01PJ](https://stacks.math.columbia.edu/tag/01PJ)
* [Stacks Project, Tag 01PK](https://stacks.math.columbia.edu/tag/01PK)
* [Stacks Project, Tag 01BB](https://stacks.math.columbia.edu/tag/01BB)
* [Stacks Project, Tag 080V](https://stacks.math.columbia.edu/tag/080V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SheafOfModules Opposite TopologicalSpace
open scoped ZeroObject

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

namespace Scheme.Modules

/-! ### The category of finitely presented modules over a given module -/

/-- The category of finitely presented modules with a morphism to `F`. It is reducible, so that it
has the instances of a full subcategory. -/
abbrev FinitePresentationOver (F : X.Modules) :=
  ObjectProperty.FullSubcategory (fun A : Over F ↦ A.left.IsFinitePresentation)

/-- The diagram of the finitely presented modules with a morphism to `F`. -/
def finitePresentationOverDiagram (F : X.Modules) : FinitePresentationOver F ⥤ X.Modules where
  obj i := i.1.left
  map f := f.1.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone on `finitePresentationOverDiagram F` with point `F` given by the morphisms to `F`. -/
def finitePresentationOverCocone (F : X.Modules) : Cocone (finitePresentationOverDiagram F) where
  pt := F
  ι :=
    { app := fun i ↦ i.1.hom
      naturality := fun _ _ f ↦ Over.w f.1 }

/-- Morphisms `f` and `g` of modules over `F` have equal composites with the projection to the
cokernel of `f - g`, which is a module over `F`. -/
private lemma exists_comp_eq_comp {F : X.Modules} (A B : FinitePresentationOver F) (f g : A ⟶ B) :
    ∃ (C : FinitePresentationOver F) (h : B ⟶ C), f ≫ h = g ≫ h := by
  let d : A.1.left ⟶ B.1.left := f.1.left - g.1.left
  have hd : d ≫ B.1.hom = 0 := by
    rw [Preadditive.sub_comp, Over.w f.1, Over.w g.1, sub_self]
  have : B.1.left.IsFinitePresentation := B.2
  have : A.1.left.IsFinitePresentation := A.2
  have : A.1.left.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation A.1.left
  refine ⟨⟨Over.mk (cokernel.desc d B.1.hom hd),
      DCAG.SheafOfModules.isFinitePresentation_cokernel d⟩,
    ObjectProperty.homMk (Over.homMk (cokernel.π d)), ?_⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sub_eq_zero.mp ?_))
  exact (Preadditive.sub_comp ..).symm.trans (cokernel.condition d)

/-- The category of finitely presented modules with a morphism to `F` is filtered. -/
instance isFiltered_finitePresentationOver (F : X.Modules) :
    IsFiltered (FinitePresentationOver F) := by
  have : IsFilteredOrEmpty (FinitePresentationOver F) :=
    { cocone_objs A B := by
        have : A.1.left.IsFinitePresentation := A.2
        have : B.1.left.IsFinitePresentation := B.2
        exact ⟨⟨Over.mk (biprod.desc A.1.hom B.1.hom), isFinitePresentation_biprod _ _⟩,
          ObjectProperty.homMk (Over.homMk biprod.inl),
          ObjectProperty.homMk (Over.homMk biprod.inr), trivial⟩
      cocone_maps := exists_comp_eq_comp }
  have : Nonempty (FinitePresentationOver F) :=
    ⟨⟨Over.mk (0 : (0 : X.Modules) ⟶ F), isFinitePresentation_zero X⟩⟩
  exact IsFiltered.mk

/-- The category of finitely presented modules with a morphism to `F` is essentially small. -/
theorem essentiallySmall_finitePresentationOver (F : X.Modules) :
    EssentiallySmall.{u} (FinitePresentationOver F) := by
  have hFT : ObjectProperty.EssentiallySmall.{u} (fun M : X.Modules ↦ M.IsFiniteType) :=
    DCAG.SheafOfModules.essentiallySmall_isFiniteType X.toRingedSpace
  let P : ObjectProperty X.Modules := fun M ↦ M.IsFinitePresentation
  have hFP : ObjectProperty.EssentiallySmall.{u} P :=
    ObjectProperty.EssentiallySmall.of_le (P := P)
      (Q := fun M : X.Modules ↦ M.IsFiniteType)
      fun M h ↦ have : M.IsFinitePresentation := h
        SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  let T : FinitePresentationOver F ⥤ CostructuredArrow P.ι F :=
    { obj A := CostructuredArrow.mk (Y := (⟨A.1.left, A.2⟩ : P.FullSubcategory)) A.1.hom
      map f := CostructuredArrow.homMk (ObjectProperty.homMk f.1.left) (Over.w f.1) }
  have : T.Full := ⟨fun f ↦ ⟨ObjectProperty.homMk (Over.homMk f.left.hom f.w), rfl⟩⟩
  have : T.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (congrArg (fun t ↦ t.left.hom) h))⟩
  exact essentiallySmall_of_fully_faithful T

/-! ### Stalks -/

/-- The stalk at a point, as a functor from modules on a scheme to abelian groups. It is reducible,
so that its colimits are found. -/
noncomputable abbrev stalkAbelianFunctor (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor _ x

/-- The morphism from the structure sheaf to `M` given by a global section of `M`. -/
noncomputable def homFromUnit (M : X.Modules) (s : Γ(M, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ M :=
  M.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun V ↦ M.presheaf.map (homOfLE le_top : V.unop ⟶ ⊤).op s)
    (by
      intro V W f
      change M.presheaf.map f (M.presheaf.map _ s) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2))

/-- The morphism `homFromUnit M s` maps `1` to `s`. -/
lemma homFromUnit_app_one (M : X.Modules) (s : Γ(M, ⊤)) :
    ((toPresheaf X).map (homFromUnit M s)).app (op ⊤)
      (1 : X.ringCatSheaf.obj.obj (op ⊤)) = s := by
  have h := congrArg (fun t ↦ t.val (op ⊤))
    (show M.unitHomEquiv (homFromUnit M s) = _ from M.unitHomEquiv.apply_symm_apply _)
  change (homFromUnit M s).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
    M.presheaf.map (𝟙 (op ⊤)) s at h
  exact h.trans (congrArg (fun k : Γ(M, ⊤) ⟶ Γ(M, ⊤) ↦ k s) (M.presheaf.map_id (op ⊤)))

/-- Taking stalks preserves colimits. -/
lemma preservesColimits_stalkAbelianFunctor (x : X) :
    PreservesColimits (stalkAbelianFunctor x) := by
  change PreservesColimits
    (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x ⋙
      forget₂ (ModuleCat (TopCat.Presheaf.stalk (C := RingCat) X.ringCatSheaf.obj x))
        AddCommGrpCat)
  infer_instance

/-- A morphism of modules that is an isomorphism on stalks is an isomorphism. -/
lemma isIso_of_isIso_stalkAbelianFunctor_map {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, IsIso ((stalkAbelianFunctor x).map f)) : IsIso f := by
  have : IsIso ((toPresheaf X).map f) := by
    have hApp (U : X.Opensᵒᵖ) : IsIso (((toPresheaf X).map f).app U) := by
      have h' (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom) := h x
      exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso
        ((SheafOfModules.toSheaf X.ringCatSheaf).map f) U.unop
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso f (toPresheaf X)

end Scheme.Modules

open Scheme.Modules

/-! ### Every germ comes from a finitely presented module over `F` -/

/-- The morphism `homFromUnit M s` maps the germ of `1` to that of `s`. -/
private lemma stalkAbelianFunctor_map_homFromUnit (M : X.Modules) (s : Γ(M, ⊤)) (x : X) :
    (stalkAbelianFunctor x).map (homFromUnit M s)
      (((toPresheaf X).obj (SheafOfModules.unit X.ringCatSheaf)).germ ⊤ x trivial
        (1 : X.ringCatSheaf.obj.obj (op ⊤))) = M.presheaf.germ ⊤ x trivial s :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).trans
    (congrArg _ (homFromUnit_app_one M s))

/-- On a quasi-compact and quasi-separated scheme, every germ of a quasi-coherent module `F` is the
image of a germ of a finitely presented module with a morphism to `F`. -/
lemma exists_isFinitePresentation_stalk_preimage [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (x : X) (s : (stalkAbelianFunctor x).obj F) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (p : G ⟶ F)
      (t : (stalkAbelianFunctor x).obj G), (stalkAbelianFunctor x).map p t = s := by
  obtain ⟨U, hxU, hU, a, ha⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens F.presheaf x s
  change X.Opens at U
  let y : U.toScheme := ⟨x, hxU⟩
  have eU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  let b : Γ(F.restrict U.ι, ⊤) := F.presheaf.map (eqToHom eU).op a
  have : (SheafOfModules.unit U.toScheme.ringCatSheaf).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _
  obtain ⟨G, hG, p, e, he⟩ := exists_finitePresentation_extension_of_hom F U hU.isCompact
    (SheafOfModules.unit U.toScheme.ringCatSheaf) (homFromUnit (F.restrict U.ι) b)
  let one : (stalkAbelianFunctor y).obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    ((toPresheaf U.toScheme).obj (SheafOfModules.unit U.toScheme.ringCatSheaf)).germ ⊤ y
      trivial (1 : U.toScheme.ringCatSheaf.obj.obj (op ⊤))
  let r := restrictStalkNatIso U.ι y
  refine ⟨G, hG, p, r.hom.app G ((stalkAbelianFunctor y).map e.inv one), ?_⟩
  have hp : (stalkAbelianFunctor y).map e.inv ≫ r.hom.app G ≫ (stalkAbelianFunctor x).map p =
      (stalkAbelianFunctor y).map (homFromUnit (F.restrict U.ι) b) ≫ r.hom.app F := by
    refine (congrArg _ (r.hom.naturality p).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r.hom.app F) ?_)
    exact ((stalkAbelianFunctor y).map_comp _ _).symm.trans
      (congrArg _ ((Iso.inv_comp_eq e).mpr he.symm))
  refine (ConcreteCategory.congr_hom hp one).trans ((congrArg (r.hom.app F)
    (stalkAbelianFunctor_map_homFromUnit (F.restrict U.ι) b y)).trans ?_)
  refine (ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app U.ι y F
    (show y ∈ (⊤ : U.toScheme.Opens) from trivial)) b).trans ?_
  exact (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res' F.presheaf _ _ _) a).trans ha

/-- A germ of a finitely presented module over `F` that is zero in `F` is zero in a further finitely
presented module over `F`. -/
lemma exists_hom_stalkAbelianFunctor_map_eq_zero [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (x : X) (i : FinitePresentationOver F)
    (s : (stalkAbelianFunctor x).obj i.1.left)
    (hs : (stalkAbelianFunctor x).map i.1.hom s = 0) :
    ∃ (j : FinitePresentationOver F) (f : i ⟶ j),
      (stalkAbelianFunctor x).map f.1.left s = 0 := by
  have : i.1.left.IsFinitePresentation := i.2
  have : i.1.left.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation _
  have : (kernel i.1.hom).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel i.1.hom
  have hex := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
    X.ringCatSheaf (ShortComplex.kernelSequence i.1.hom)).mp
    (ShortComplex.kernelSequence_exact i.1.hom) x
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).mp hex s hs
  obtain ⟨G, hG, q, v, hv⟩ :=
    exists_isFinitePresentation_stalk_preimage (kernel i.1.hom) x t
  have : G.IsFinitePresentation := hG
  let d : G ⟶ i.1.left := q ≫ kernel.ι i.1.hom
  have hd : d ≫ i.1.hom = 0 := by simp [d]
  have : G.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation G
  have : (cokernel d).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel d
  let j : FinitePresentationOver F := ⟨Over.mk (cokernel.desc d i.1.hom hd),
    show (cokernel d).IsFinitePresentation from inferInstance⟩
  let f : i ⟶ j := ObjectProperty.homMk (Over.homMk (cokernel.π d))
  refine ⟨j, f, ?_⟩
  have hds : (stalkAbelianFunctor x).map d v = s := by
    rwa [Functor.map_comp, ConcreteCategory.comp_apply, hv]
  rw [← hds]
  change (stalkAbelianFunctor x).map (cokernel.π d) ((stalkAbelianFunctor x).map d v) = 0
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition]
  exact congr($((stalkAbelianFunctor x).map_zero _ _) v)

/-- The stalk of `F` is the colimit of the stalks of the finitely presented modules with a morphism
to `F`. -/
noncomputable def isColimitStalkMapCoconeFinitePresentationOver [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] (x : X) :
    IsColimit ((stalkAbelianFunctor x ⋙ forget AddCommGrpCat).mapCocone
      (finitePresentationOverCocone F)) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro s
    obtain ⟨G, hG, p, t, ht⟩ := exists_isFinitePresentation_stalk_preimage F x s
    exact ⟨⟨Over.mk p, hG⟩, t, ht.symm⟩
  · intro i a b h
    change (stalkAbelianFunctor x).obj i.1.left at a b
    change (stalkAbelianFunctor x).map i.1.hom a = (stalkAbelianFunctor x).map i.1.hom b at h
    obtain ⟨j, f, hf⟩ := exists_hom_stalkAbelianFunctor_map_eq_zero F x i (a - b)
      (by
        change ((stalkAbelianFunctor x).map i.1.hom).hom (a - b) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h)
    refine ⟨j, f, ?_⟩
    change (stalkAbelianFunctor x).map f.1.left a = (stalkAbelianFunctor x).map f.1.left b
    apply sub_eq_zero.mp
    change ((stalkAbelianFunctor x).map f.1.left).hom (a - b) = 0 at hf
    rwa [map_sub] at hf

/-! ### The two colimit presentations -/

/-- A quasi-coherent module on a quasi-compact and quasi-separated scheme is a filtered colimit of
finitely presented modules ([Stacks, Tag 01PJ]). -/
@[stacks 01PJ]
theorem exists_filtered_diagram_of_isFinitePresentation (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ (I : Type u) (inst : SmallCategory I),
      let _ := inst
      ∃ (_ : IsFiltered I) (D : CategoryTheory.Functor I X.Modules)
        (φ : NatTrans D ((Functor.const I).obj F)),
        (∀ i, (D.obj i).IsFinitePresentation) ∧
          Nonempty (IsColimit (Cocone.mk F φ)) := by
  have := essentiallySmall_finitePresentationOver F
  let I := SmallModel.{u} (FinitePresentationOver F)
  let e : I ≌ FinitePresentationOver F := (equivSmallModel (FinitePresentationOver F)).symm
  have : IsFiltered I := IsFiltered.of_equivalence e.symm
  let D := e.functor ⋙ finitePresentationOverDiagram F
  let c : Cocone D := (finitePresentationOverCocone F).whisker e.functor
  let q : colimit D ⟶ F := colimit.desc D c
  have hq : IsIso q := by
    refine isIso_of_isIso_stalkAbelianFunctor_map _ fun x ↦ ?_
    have : PreservesColimits (stalkAbelianFunctor x) := preservesColimits_stalkAbelianFunctor x
    let h₁ := isColimitOfPreserves (stalkAbelianFunctor x) (colimit.isColimit D)
    have : ReflectsColimit (D ⋙ stalkAbelianFunctor x) (forget AddCommGrpCat) :=
      reflectsColimit_of_reflectsIsomorphisms _ _
    have h₂ : IsColimit ((stalkAbelianFunctor x).mapCocone c) :=
      isColimitOfReflects (forget AddCommGrpCat)
        ((isColimitStalkMapCoconeFinitePresentationOver F x).whiskerEquivalence e)
    have heq : (stalkAbelianFunctor x).map q =
        h₁.desc ((stalkAbelianFunctor x).mapCocone c) :=
      h₁.hom_ext fun i ↦
        (((stalkAbelianFunctor x).map_comp (colimit.ι D i) q).symm.trans
            (congrArg (fun m ↦ (stalkAbelianFunctor x).map m) (colimit.ι_desc c i))).trans
          (h₁.fac ((stalkAbelianFunctor x).mapCocone c) i).symm
    rw [heq]
    exact h₁.nonempty_isColimit_iff_isIso_desc.mp ⟨h₂⟩
  exact ⟨I, inferInstance, inferInstance, D, c.ι, fun i ↦ (e.functor.obj i).2,
    (colimit.isColimit D).nonempty_isColimit_iff_isIso_desc.mpr hq⟩

/-- A quasi-coherent module on a quasi-compact and quasi-separated scheme is a directed colimit of
finitely presented modules ([Stacks, Tag 01PK]). -/
@[stacks 01PK]
theorem exists_directed_system_of_isFinitePresentation (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ (I : Type u) (_ : PartialOrder I) (_ : Nonempty I)
      (_ : IsDirected I (· ≤ ·)) (D : I ⥤ X.Modules)
      (φ : D ⟶ (Functor.const I).obj F),
      (∀ i, (D.obj i).IsFinitePresentation) ∧
        Nonempty (IsColimit (Cocone.mk F φ)) := by
  obtain ⟨J, _, _, G, φ, hfinite, ⟨hcolim⟩⟩ :=
    exists_filtered_diagram_of_isFinitePresentation X F
  obtain ⟨I, _, hI, hIne, e, he⟩ := CategoryTheory.IsFiltered.exists_directed J
  exact ⟨I, inferInstance, hIne, hI, e ⋙ G, Functor.whiskerLeft e φ, fun i ↦ hfinite _,
    ⟨(Functor.Final.isColimitWhiskerEquiv e _).symm hcolim⟩⟩

end AlgebraicGeometry
