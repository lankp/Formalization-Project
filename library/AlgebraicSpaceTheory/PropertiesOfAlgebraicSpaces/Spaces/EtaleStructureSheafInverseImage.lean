/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleStructureSheafInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget

/-!
# The inverse image of the structure sheaf along an étale morphism

## Main definitions

* `AlgebraicGeometry.Space.FMap.compSource`: the composition of an `f`-map with a morphism of
  presheaves on the source.
* `AlgebraicGeometry.Space.identityChartDiagram`: the diagram over an étale morphism `f` of a chart
  `U` of `X` and the chart `U` of `Y`, with the identity of `U`.
* `AlgebraicGeometry.Space.chartDiagramTargetMap`: the morphism from `U`, as a chart of `Y`, to `V`
  that belongs to a diagram of charts over an étale morphism.
* `AlgebraicGeometry.Space.fMapRestrictionEquiv`: for an étale morphism `f`, the `f`-maps from `G`
  to `F` are the homomorphisms from the restriction of `G` to `F`.
* `AlgebraicGeometry.Space.etaleStructureSheafIso`: the isomorphism `f⁻¹𝒪_Y ≅ 𝒪_X` of an étale
  morphism.

## Main results

* `AlgebraicGeometry.Space.descendedHomTypeU_source_map`: the homomorphism `descendedHomTypeU` of an
  `f`-map is natural in the sheaf on the source.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse_source_map_of_presentation`: the
  homomorphism of an `f`-map is natural in the sheaf on the source, for restrictions of sheaves on
  étale spaces.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse_source_map`: the homomorphism of an
  `f`-map is natural in the sheaf on the source.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse_symm_app_map`: the `f`-map of a
  homomorphism is natural in the sheaf on the source.
* `AlgebraicGeometry.Space.isIso_fSharpInverseImage_of_isEtale`: the homomorphism `f⁻¹𝒪_Y ⟶ 𝒪_X` of
  an étale morphism is an isomorphism.

## References

* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### Naturality of the chart correspondence in the sheaf on the source -/

/-- The composition of an `f`-map with a morphism of presheaves on the source. -/
def FMap.compSource {P P' : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type v}
    {Q : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w}
    (ξ : FMap B S hS X.1 Y.1 f.hom P Q) (α : P ⟶ P') :
    FMap B S hS X.1 Y.1 f.hom P' Q where
  app d s := α.app (op d.U) (ξ.app d s)
  naturality d d' i j h s := by
    rw [ξ.naturality d d' i j h s]
    exact NatTrans.naturality_apply α i.op (ξ.app d s)

/-- The value of `FMap.compSource` on a section. -/
@[simp]
theorem FMap.compSource_app {P P' : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type v}
    {Q : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w}
    (ξ : FMap B S hS X.1 Y.1 f.hom P Q) (α : P ⟶ P')
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (s : Q.obj (op d.V)) :
    (FMap.compSource B S hS f ξ α).app d s = α.app (op d.U) (ξ.app d s) :=
  rfl

/-- Morphisms of sheaves of sets that agree on every section are equal. -/
private theorem sheaf_hom_ext_apply {C : Type*} [Category C] {J : GrothendieckTopology C}
    {F G : Sheaf J (Type u)} {a b : F ⟶ G}
    (h : ∀ (U : Cᵒᵖ) (s : F.obj.obj U), a.hom.app U s = b.hom.app U s) : a = b := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply TypeCat.homEquiv.injective
  funext s
  exact h U s

/-- The homomorphism `descendedHomTypeU` of an `f`-map is natural in the sheaf on the source. -/
theorem descendedHomTypeU_source_map
    (F F' : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (H H' : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
    (i' : F' ≅ (smallEtaleComparisonRestriction B S hS X).obj H')
    (α : F ⟶ F') (φ : H ⟶ H')
    (hφ : i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map φ = α ≫ i'.hom)
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    descendedHomTypeU B S hS f F G H i ξ ≫
        (spacesDirectImageRestrictionTypeU B S hS f).map φ =
      descendedHomTypeU B S hS f F' G H' i' (FMap.compSource B S hS f ξ α.hom) := by
  refine sheaf_hom_ext_apply fun V s ↦ ?_
  obtain ⟨V⟩ := V
  refine spacesEtale_section_ext_charts B S hS X (chartBaseChange B S hS f V) H'
    (fun U k ↦ ?_)
  change H'.obj.map k.op
    (φ.hom.app _ (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)) =
      H'.obj.map k.op (fMapDescendedSectionTypeU B S hS f F' G H' i'
        (FMap.compSource B S hS f ξ α.hom) V s)
  rw [← NatTrans.naturality_apply φ.hom k.op
    (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)]
  refine (congrArg (fun t ↦ φ.hom.app (op ((comparisonFunctor B S hS X).obj U)) t)
    (descendedSectionTypeU_restrict B S hS f F G H i ξ U V k s)).trans ?_
  refine Eq.trans ?_ (descendedSectionTypeU_restrict B S hS f F' G H' i'
    (FMap.compSource B S hS f ξ α.hom) U V k s).symm
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun a ↦ a.hom) hφ) (op U)) _

/-- The homomorphism of an `f`-map is natural in the sheaf on the source, for restrictions of
sheaves on étale spaces. -/
theorem fMapEquivPushforwardHomRingUniverse_source_map_of_presentation
    (F F' : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (H H' : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
    (i' : F' ≅ (smallEtaleComparisonRestriction B S hS X).obj H')
    (α : F ⟶ F') (φ : H ⟶ H')
    (hφ : i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map φ = α ≫ i'.hom)
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    fMapEquivPushforwardHomRingUniverse B S hS f F' G
        (FMap.compSource B S hS f ξ α.hom) =
      fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map α := by
  let P := (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward
  let n := (smallEtaleRingedToposHomPushforwardIso B S hS f).hom
  let D := spacesDirectImageRestrictionTypeU B S hS f
  refine (cancel_mono (P.map i'.hom ≫ n.app H')).mp ?_
  have hnat : P.map ((smallEtaleComparisonRestriction B S hS X).map φ) ≫ n.app H' =
      n.app H ≫ D.map φ := n.naturality φ
  have hmid : (P.map i.hom ≫ n.app H) ≫ D.map φ = P.map α ≫ P.map i'.hom ≫ n.app H' := by
    rw [Category.assoc, ← hnat, ← P.map_comp_assoc, hφ, P.map_comp_assoc]
  calc fMapEquivPushforwardHomRingUniverse B S hS f F' G
          (FMap.compSource B S hS f ξ α.hom) ≫ (P.map i'.hom ≫ n.app H')
      = descendedHomTypeU B S hS f F' G H' i' (FMap.compSource B S hS f ξ α.hom) :=
        fMapEquivPushforwardHomRingUniverse_comparison B S hS f F' G H' i' _
    _ = descendedHomTypeU B S hS f F G H i ξ ≫ D.map φ :=
        (descendedHomTypeU_source_map B S hS f F F' G H H' i i' α φ hφ ξ).symm
    _ = (fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫ (P.map i.hom ≫ n.app H)) ≫
          D.map φ := by
        rw [← fMapEquivPushforwardHomRingUniverse_comparison B S hS f F G H i ξ]
    _ = fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
          (P.map α ≫ (P.map i'.hom ≫ n.app H')) :=
        (Category.assoc _ _ _).trans (congrArg (fun m ↦ _ ≫ m) hmid)
    _ = _ := (Category.assoc _ _ _).symm

/-- The homomorphism of an `f`-map is natural in the sheaf on the source. -/
theorem fMapEquivPushforwardHomRingUniverse_source_map
    (F F' : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) (α : F ⟶ F')
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    fMapEquivPushforwardHomRingUniverse B S hS f F' G
        (FMap.compSource B S hS f ξ α.hom) =
      fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map α :=
  fMapEquivPushforwardHomRingUniverse_source_map_of_presentation B S hS f F F' G
    ((smallEtaleComparisonRestriction B S hS X).objPreimage F)
    ((smallEtaleComparisonRestriction B S hS X).objPreimage F')
    ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm
    ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F').symm α
    ((smallEtaleComparisonRestriction B S hS X).preimage
      (((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm.inv ≫ α ≫
        ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F').symm.hom))
    (by
      rw [Functor.map_preimage]
      exact Iso.hom_inv_id_assoc _ _) ξ

/-- The `f`-map of a homomorphism is natural in the sheaf on the source. -/
theorem fMapEquivPushforwardHomRingUniverse_symm_app_map
    (F F' : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) (α : F ⟶ F')
    (β : G ⟶ (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.obj F)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (s : G.obj.obj (op d.V)) :
    ((fMapEquivPushforwardHomRingUniverse B S hS f F' G).symm
        (β ≫ (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map α)).app d s =
      α.hom.app (op d.U)
        (((fMapEquivPushforwardHomRingUniverse B S hS f F G).symm β).app d s) := by
  have h := fMapEquivPushforwardHomRingUniverse_source_map B S hS f F F' G α
    ((fMapEquivPushforwardHomRingUniverse B S hS f F G).symm β)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  exact congrArg (fun ξ : FMap B S hS X.1 Y.1 f.hom F'.obj G.obj ↦ ξ.app d s)
    (Equiv.symm_apply_apply _ _)

/-! ### `f`-maps along an étale morphism -/

variable (hf : IsEtale B S hS f.hom)

/-- The diagram over an étale morphism `f` of a chart `U` of `X` and the chart `U` of `Y`, with the
identity of `U`. -/
def identityChartDiagram (U : SmallEtale B S hS X.1) :
    ChartDiagram B S hS X.1 Y.1 f.hom :=
  ⟨U, (smallEtalePostcomp B S hS f hf).obj U, 𝟙 _, by simp [smallEtalePostcomp]⟩

/-- The morphism from `U`, as a chart of `Y`, to `V` that belongs to a diagram of charts over an
étale morphism. -/
def chartDiagramTargetMap (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (smallEtalePostcomp B S hS f hf).obj d.U ⟶ d.V :=
  ObjectProperty.homMk (CostructuredArrow.homMk d.g d.comm.symm)

/-- The homomorphism from the restriction of `G` to `F` given by an `f`-map, for an étale morphism
`f`. -/
def restrictionHomOfFMap {F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)}
    {G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)}
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    ((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous
      (Type u) (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)).obj G ⟶ F :=
  ⟨{
    app := fun U ↦ TypeCat.ofHom (ξ.app (identityChartDiagram B S hS f hf U.unop))
    naturality := by
      intro U V k
      apply TypeCat.homEquiv.injective
      funext s
      exact ξ.naturality (identityChartDiagram B S hS f hf U.unop)
        (identityChartDiagram B S hS f hf V.unop) k.unop
        ((smallEtalePostcomp B S hS f hf).map k.unop)
        (by simp [identityChartDiagram, smallEtalePostcomp]) s }⟩

/-- The `f`-map given by a homomorphism from the restriction of `G` to `F`, for an étale morphism
`f`. -/
def fMapOfRestrictionHom {F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)}
    {G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)}
    (α : ((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous
      (Type u) (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)).obj G ⟶ F) :
    FMap B S hS X.1 Y.1 f.hom F.obj G.obj where
  app := fun d s ↦ α.hom.app (op d.U) (G.obj.map (chartDiagramTargetMap B S hS f hf d).op s)
  naturality := by
    intro d d' iU jV h s
    have hcomm : chartDiagramTargetMap B S hS f hf d' ≫ jV =
        (smallEtalePostcomp B S hS f hf).map iU ≫ chartDiagramTargetMap B S hS f hf d :=
      ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h.symm)
    have hα := α.hom.naturality_apply iU.op
      (G.obj.map (chartDiagramTargetMap B S hS f hf d).op s)
    dsimp at hα ⊢
    rw [← hα]
    congr 1
    change G.obj.map (chartDiagramTargetMap B S hS f hf d').op (G.obj.map jV.op s) =
      G.obj.map ((smallEtalePostcomp B S hS f hf).map iU).op
        (G.obj.map (chartDiagramTargetMap B S hS f hf d).op s)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun k ↦ G.obj.map k s) (congrArg Quiver.Hom.op hcomm)

/-- For an étale morphism `f`, the `f`-maps from `G` to `F` are the homomorphisms from the
restriction of `G` to `F`. -/
def fMapRestrictionEquiv
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) :
    FMap B S hS X.1 Y.1 f.hom F.obj G.obj ≃
      (((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous
        (Type u) (SmallEtale.topology B S hS X.1)
        (SmallEtale.topology B S hS Y.1)).obj G ⟶ F) where
  toFun ξ := restrictionHomOfFMap B S hS f hf ξ
  invFun α := fMapOfRestrictionHom B S hS f hf α
  left_inv ξ := by
    obtain ⟨app, nat⟩ := ξ
    change FMap.mk _ _ = FMap.mk _ _
    congr 1
    funext d s
    refine (nat d (identityChartDiagram B S hS f hf d.U) (𝟙 _)
      (chartDiagramTargetMap B S hS f hf d) rfl s).trans ?_
    change F.obj.map (𝟙 _) _ = _
    exact ConcreteCategory.congr_hom (F.obj.map_id _) _
  right_inv α := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦
      TypeCat.homEquiv.injective (funext fun s ↦ ?_)))
    change α.hom.app U (G.obj.map (𝟙 _) s) = _
    exact congrArg (fun t ↦ α.hom.app U t) (ConcreteCategory.congr_hom (G.obj.map_id _) s)

/-! ### The structure map of an étale morphism is invertible -/

/-- A morphism is an isomorphism if composition with it has a retraction that is bijective. -/
private theorem isIso_of_homEquiv_comp {C : Type*} [Category.{v} C] {P Q : C} (a : P ⟶ Q)
    (e : ∀ T : C, (P ⟶ T) ≃ (Q ⟶ T)) (he : ∀ (T : C) (k : Q ⟶ T), e T (a ≫ k) = k) :
    IsIso a := by
  refine isIso_of_coyoneda_map_bijective a fun T ↦ ?_
  have h : (fun k : Q ⟶ T ↦ a ≫ k) = (e T).symm := by
    funext k
    exact (e T).injective ((he T k).trans ((e T).apply_symm_apply k).symm)
  rw [h]
  exact (e T).symm.bijective

include hf

/-- The `f`-map of the composite of the structure homomorphism with `k`, on the identity of a
chart, is `k`. -/
private theorem fMapEquivPushforwardHomRingUniverse_symm_fSharp_app
    {T : Sheaf (SmallEtale.topology B S hS X.1) (Type u)}
    (k : (smallEtaleRingedTopos B S hS X).forgetRing.obj (smallEtaleRingedTopos B S hS X).O ⟶ T)
    (U : SmallEtale B S hS X.1)
    (s : ((smallEtaleRingedTopos B S hS Y).forgetRing.obj
      (smallEtaleRingedTopos B S hS Y).O).obj.obj (op ((smallEtalePostcomp B S hS f hf).obj U))) :
    ((fMapEquivPushforwardHomRingUniverse B S hS f T
        ((smallEtaleRingedTopos B S hS Y).forgetRing.obj (smallEtaleRingedTopos B S hS Y).O)).symm
      ((smallEtaleRingedTopos B S hS Y).forgetRing.map (smallEtaleRingedToposHom B S hS f).fSharp ≫
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map k)).app
      (identityChartDiagram B S hS f hf U) s = k.hom.app (op U) s := by
  refine (fMapEquivPushforwardHomRingUniverse_symm_app_map B S hS f _ T _ k
    ((smallEtaleRingedTopos B S hS Y).forgetRing.map (smallEtaleRingedToposHom B S hS f).fSharp)
    (identityChartDiagram B S hS f hf U) s).trans (congrArg (fun t ↦ k.hom.app (op U) t) ?_)
  refine (smallEtaleRingedToposHom_chart B S hS f (identityChartDiagram B S hS f hf U) s).trans ?_
  change Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map (𝟙 _))) s = s
  rw [(BigFppfOver.toScheme B S hS).map_id]
  change Scheme.Γ.map (𝟙 _) s = s
  exact ConcreteCategory.congr_hom (Scheme.Γ.map_id _) s

/-- The homomorphism `f⁻¹𝒪_Y ⟶ 𝒪_X` of an étale morphism is an isomorphism. -/
@[stacks 03LV "the inverse image of the structure sheaf, h⁻¹𝒪_V = 𝒪_U"]
theorem isIso_fSharpInverseImage_of_isEtale :
    IsIso (smallEtaleRingedToposHom B S hS f).fSharpInverseImage := by
  suffices h : IsIso ((smallEtaleRingedTopos B S hS X).forgetRing.map
      (smallEtaleRingedToposHom B S hS f).fSharpInverseImage) from
    isIso_of_reflects_iso _ (smallEtaleRingedTopos B S hS X).forgetRing
  rw [AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv
    (smallEtaleRingedToposHom B S hS f)]
  set Φ := smallEtaleRingedToposHom B S hS f
  set OX := (smallEtaleRingedTopos B S hS X).forgetRing.obj
    (smallEtaleRingedTopos B S hS X).O
  set OY := (smallEtaleRingedTopos B S hS Y).forgetRing.obj
    (smallEtaleRingedTopos B S hS Y).O
  refine isIso_of_homEquiv_comp _
    (fun T ↦ ((Φ.toToposHom.adj.homEquiv OY T).trans
      (fMapEquivPushforwardHomRingUniverse B S hS f T OY).symm).trans
        (fMapRestrictionEquiv B S hS f hf T OY)) (fun T k ↦ ?_)
  have hak : Φ.toToposHom.adj.homEquiv OY T
        ((Φ.toToposHom.adj.homEquiv OY OX).symm
          ((smallEtaleRingedTopos B S hS Y).forgetRing.map Φ.fSharp) ≫ k) =
      (smallEtaleRingedTopos B S hS Y).forgetRing.map Φ.fSharp ≫
        Φ.toToposHom.pushforward.map k := by
    rw [Φ.toToposHom.adj.homEquiv_naturality_right]
    exact congrArg (fun q ↦ q ≫ Φ.toToposHom.pushforward.map k)
      ((Φ.toToposHom.adj.homEquiv OY OX).apply_symm_apply _)
  refine sheaf_hom_ext_apply fun U s ↦ ?_
  change ((fMapEquivPushforwardHomRingUniverse B S hS f T OY).symm
    (Φ.toToposHom.adj.homEquiv OY T
      ((Φ.toToposHom.adj.homEquiv OY OX).symm
        ((smallEtaleRingedTopos B S hS Y).forgetRing.map Φ.fSharp) ≫ k))).app
      (identityChartDiagram B S hS f hf U.unop) s = k.hom.app U s
  rw [hak]
  exact fMapEquivPushforwardHomRingUniverse_symm_fSharp_app B S hS f hf k U.unop s

/-- The isomorphism `f⁻¹𝒪_Y ≅ 𝒪_X` of an étale morphism. -/
@[stacks 03LV "inverse image of the structure sheaf"]
noncomputable def etaleStructureSheafIso :
    (DCAG.Sheaves.ToposPushforward.inverseImageCommRingFunctor
        (smallEtaleRingedToposHom B S hS f).toToposHom).obj
      (smallEtaleRingedTopos B S hS Y).O ≅ (smallEtaleRingedTopos B S hS X).O :=
  haveI := isIso_fSharpInverseImage_of_isEtale B S hS f hf
  asIso (smallEtaleRingedToposHom B S hS f).fSharpInverseImage

end AlgebraicGeometry.Space

end
