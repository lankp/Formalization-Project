/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalDenseOpenIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOpenEmbedding
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen

/-!
# Birational morphisms are isomorphisms between dense open subspaces

Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with finitely many irreducible
components.  If `f` is locally of finite type and `Y` reduced, or `f` is locally of finite
presentation, then `f` restricts to an isomorphism between dense open subspaces.

## Main results

* `AlgebraicGeometry.Space.exists_dense_isOpenSubspace_isIso_of_isBirational`: the statement above
  (Stacks 0BBE).

## Implementation notes

`X` and `Y` have dense open subschemes `A` and `C` with `f(A) ⊆ C`.  The morphism `A ⟶ C` is
birational, so the statement for schemes (Stacks 0BAC) applies.

## References

* [Stacks Project, Tag 0ACV](https://stacks.math.columbia.edu/tag/0ACV)
* [Stacks Project, Tag 0BAC](https://stacks.math.columbia.edu/tag/0BAC)
* [Stacks Project, Tag 0BBE](https://stacks.math.columbia.edu/tag/0BBE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

/-- An open embedding with dense range is a bijection on the generic points of the irreducible
components, if the target has finitely many components. -/
private theorem bijOn_genericPoints_of_isOpenEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {i : α → β} (hi : Topology.IsOpenEmbedding i) (hd : DenseRange i)
    (hfin : (irreducibleComponents β).Finite) :
    Set.BijOn i (genericPoints α) (genericPoints β) := by
  refine ⟨fun x hx ↦ hi.mem_genericPoints hx, hi.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mem_of_mem_genericPoints_of_dense hi.isOpen_range hd hfin hy
  exact ⟨x, hi.mem_genericPoints_of_image hy, rfl⟩

/-- Let `i : α → α'` and `j : β → β'` be open embeddings with dense range and `g : α → β` the
restriction of `f : α' → β'`.  If `f` is a bijection on the generic points of the irreducible
components, then so is `g`. -/
private theorem bijOn_genericPoints_of_comp_eq {α β α' β' : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace α'] [TopologicalSpace β'] {i : α → α'} {j : β → β'}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j) (hid : DenseRange i)
    (hjd : DenseRange j) (hα : (irreducibleComponents α').Finite)
    (hβ : (irreducibleComponents β').Finite) {f : α' → β'} {g : α → β} (h : j ∘ g = f ∘ i)
    (hf : Set.BijOn f (genericPoints α') (genericPoints β')) :
    Set.BijOn g (genericPoints α) (genericPoints β) := by
  have hi' := bijOn_genericPoints_of_isOpenEmbedding hi hid hα
  have hj' := bijOn_genericPoints_of_isOpenEmbedding hj hjd hβ
  have hfi : Set.BijOn (j ∘ g) (genericPoints α) (genericPoints β') := h ▸ hf.comp hi'
  refine ⟨fun a ha ↦ hj.mem_genericPoints_of_image (hfi.mapsTo ha), .of_comp hfi.injOn,
    fun b hb ↦ ?_⟩
  obtain ⟨a, ha, hab⟩ := hfi.surjOn (hj'.mapsTo hb)
  exact ⟨a, ha, hj.injective hab⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- An open subscheme `u : A ⟶ X` of an algebraic space gives an open embedding of topological
spaces `A → |X|`. -/
private theorem isOpenEmbedding_comp_symm {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {A : BigFppfOver B S hS}
    {u : yoneda.obj A ⟶ X} (hu : IsOpenImmersion B S hS u) :
    Topology.IsOpenEmbedding (pointsMap B S hS _ u ∘ (schemePointsHomeomorph B S hS A).symm) :=
  (isOpenEmbedding_pointsMap B S hS u hu).comp
    (schemePointsHomeomorph B S hS A).symm.isOpenEmbedding

/-- Let `i : A ⟶ A₀` be an open subscheme with dense range and `u : A₀ ⟶ X` a morphism with dense
image in `|X|`.  Then `i ≫ u` has dense image. -/
private theorem denseRange_pointsMap_comp {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {A A₀ : BigFppfOver B S hS} {i : A ⟶ A₀} (hi : DenseRange ((BigFppfOver.toScheme B S hS).map i))
    {u : yoneda.obj A₀ ⟶ X} (hu : DenseRange (pointsMap B S hS _ u)) :
    DenseRange (pointsMap B S hS _ (yoneda.map i ≫ u)) := by
  rw [pointsMap_comp, pointsMap_yoneda_eq_conj]
  exact hu.comp ((schemePointsHomeomorph B S hS A₀).symm.surjective.denseRange.comp
    (hi.comp (schemePointsHomeomorph B S hS A).surjective.denseRange (Scheme.Hom.continuous _))
    (Homeomorph.continuous _)) (continuous_pointsMap B S hS u)

/-- An open subset of the points of a scheme `A₀` is given by an open subscheme. -/
private theorem exists_isOpenImmersion_range_pointsMap_eq {A₀ : BigFppfOver B S hS}
    {D : Set (points B S hS (yoneda.obj A₀))} (hD : IsOpen D) :
    ∃ (A : BigFppfOver B S hS) (i : A ⟶ A₀), IsOpenImmersion B S hS (yoneda.map i) ∧
      Set.range (pointsMap B S hS _ (yoneda.map i)) = D := by
  obtain ⟨A, i, hi, hr, -⟩ := exists_restrict_bigFppfOver A₀
    ⟨_, (schemePointsHomeomorph B S hS A₀).isOpenMap D hD⟩
  refine ⟨A, i, presheaf_yoneda_map_of_inverseImage B S hS inferInstance i hi, ?_⟩
  rw [pointsMap_yoneda_eq_conj, ← Function.comp_assoc,
    (schemePointsHomeomorph B S hS A).surjective.range_comp, Set.range_comp, hr]
  exact (schemePointsHomeomorph B S hS A₀).toEquiv.symm_image_image D

/-- A decent algebraic space has a dense open subscheme. -/
private theorem exists_isOpenImmersion_denseRange
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hdense : HasDenseRepresentableOpenSubspace B S hS X) :
    ∃ (A : BigFppfOver B S hS) (u : yoneda.obj A ⟶ X), IsOpenImmersion B S hS u ∧
      DenseRange (pointsMap B S hS (yoneda.obj A) u) := by
  obtain ⟨G, hGopen, hGrep, hGdense⟩ := hdense
  have _ : G.toFunctor.IsRepresentable := hGrep
  refine ⟨G.toFunctor.reprX, G.toFunctor.reprW.hom ≫ G.ι,
    MorphismProperty.RespectsIso.precomp _ G.toFunctor.reprW.hom G.ι hGopen.2, ?_⟩
  rw [DenseRange, pointsMap_comp, (pointsMap_surjective_of_isIso B S hS _).range_comp]
  exact hGdense

section Charts

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X)
    (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))

/-- A birational morphism is a bijection on the generic points of dense open subschemes `A ⊆ X` and
`C ⊆ Y` with `f(A) ⊆ C`. -/
private theorem bijOn_genericPoints_toScheme_map_of_charts
    {f : X ⟶ Y} (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f)
    {A C : BigFppfOver B S hS}
    {u : yoneda.obj A ⟶ X} (hu : IsOpenImmersion B S hS u)
    {v : yoneda.obj C ⟶ Y} (hv : IsOpenImmersion B S hS v)
    (hudense : DenseRange (pointsMap B S hS (yoneda.obj A) u))
    (hvdense : DenseRange (pointsMap B S hS (yoneda.obj C) v))
    {g : A ⟶ C} (hcomm : yoneda.map g ≫ v = u ≫ f) :
    Set.BijOn ((BigFppfOver.toScheme B S hS).map g)
      (genericPoints ((BigFppfOver.toScheme B S hS).obj A))
      (genericPoints ((BigFppfOver.toScheme B S hS).obj C)) := by
  refine bijOn_genericPoints_of_comp_eq (isOpenEmbedding_comp_symm B S hS hu)
    (isOpenEmbedding_comp_symm B S hS hv)
    (hudense.comp (Homeomorph.surjective _).denseRange (continuous_pointsMap B S hS u))
    (hvdense.comp (Homeomorph.surjective _).denseRange (continuous_pointsMap B S hS v))
    hfiniteX hfiniteY ?_ (hbir.bijOn B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY)
  rw [← Function.comp_assoc (pointsMap B S hS X f), ← pointsMap_comp, ← hcomm, pointsMap_comp,
    pointsMap_yoneda_eq_conj]
  funext a
  simp

/-- A birational morphism induces isomorphisms on the stalks at the generic points of an open
subscheme `A ⊆ X` that maps to an open subscheme `C ⊆ Y`. -/
private theorem isIso_stalkMap_toScheme_map_of_charts
    {f : X ⟶ Y} (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f)
    {A C : BigFppfOver B S hS}
    {u : yoneda.obj A ⟶ X} (hu : IsOpenImmersion B S hS u)
    {v : yoneda.obj C ⟶ Y} (hv : IsOpenImmersion B S hS v)
    {g : A ⟶ C} (hcomm : yoneda.map g ≫ v = u ≫ f)
    (a : (BigFppfOver.toScheme B S hS).obj A)
    (ha : a ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj A)) :
    IsIso (((BigFppfOver.toScheme B S hS).map g).stalkMap a) := by
  obtain ⟨p, rfl⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS A a
  let c : GenericChart B S hS (pointsMap B S hS _ u (p.class B S hS _)) :=
    { U := A, immersion := u, isOpen := hu, point := p, mapsTo := rfl }
  have hx : pointsMap B S hS _ u (p.class B S hS _) ∈ genericPoints (points B S hS X) := by
    refine (isOpenEmbedding_pointsMap B S hS u hu).mem_genericPoints ?_
    exact ((schemePointsHomeomorph B S hS A).mem_genericPoints_iff _).1 ha
  let d : GenericChart B S hS (pointsMap B S hS X f (pointsMap B S hS _ u (p.class B S hS _))) :=
    { U := C
      immersion := v
      isOpen := hv
      point := p.map B S hS _ (yoneda.map g)
      mapsTo := by
        rw [← pointsMap_class, ← pointsMap_comp_apply, hcomm, pointsMap_comp_apply] }
  exact hbir.isIso_stalkMap B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hx c d g hcomm.symm
    (schemePoint_map_yoneda B S hS g p).symm

/-- A birational morphism restricts to a birational morphism of dense open subschemes. -/
private theorem isBirational_toScheme_map_of_charts
    {f : X ⟶ Y} (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f)
    {A C : BigFppfOver B S hS}
    {u : yoneda.obj A ⟶ X} (hu : IsOpenImmersion B S hS u)
    {v : yoneda.obj C ⟶ Y} (hv : IsOpenImmersion B S hS v)
    (hudense : DenseRange (pointsMap B S hS (yoneda.obj A) u))
    (hvdense : DenseRange (pointsMap B S hS (yoneda.obj C) v))
    {g : A ⟶ C} (hcomm : yoneda.map g ≫ v = u ≫ f) :
    _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map g) :=
  ⟨bijOn_genericPoints_toScheme_map_of_charts B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY
      hbir hu hv hudense hvdense hcomm,
    fun a ha ↦ isIso_stalkMap_toScheme_map_of_charts B S hS hX hY hdecentX hdecentY
      hfiniteX hfiniteY hbir hu hv hcomm a ha⟩

end Charts

/-- A birational morphism `f : X ⟶ Y` of decent algebraic spaces restricts to a morphism `A ⟶ C`
of dense open subschemes. -/
private theorem exists_dense_charts {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X) (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y) (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f) :
    ∃ (A C : BigFppfOver B S hS) (u : yoneda.obj A ⟶ X) (v : yoneda.obj C ⟶ Y) (g : A ⟶ C),
      IsOpenImmersion B S hS u ∧ IsOpenImmersion B S hS v ∧ DenseRange (pointsMap B S hS _ u) ∧
      DenseRange (pointsMap B S hS _ v) ∧ yoneda.map g ≫ v = u ≫ f := by
  have : QuasiSober (points B S hS X) := quasiSober_points_of_isDecentSpace B S hS hX hdecentX
  obtain ⟨A₀, u₀, hu₀, hu₀d⟩ := exists_isOpenImmersion_denseRange B S hS
    (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecentX)
  obtain ⟨C, v, hv, hvd⟩ := exists_isOpenImmersion_denseRange B S hS
    (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecentY)
  have hvo := isOpen_range_pointsMap_of_isOpenImmersion B S hS v hv
  obtain ⟨A, i, hi, hir⟩ := exists_isOpenImmersion_range_pointsMap_eq B S hS
    (hvo.preimage (continuous_pointsMap B S hS (u₀ ≫ f)))
  have hu : ∀ x, x ∈ Set.range (pointsMap B S hS _ (yoneda.map i ≫ u₀)) ↔
      x ∈ Set.range (pointsMap B S hS _ u₀) ∧ pointsMap B S hS X f x ∈
        Set.range (pointsMap B S hS _ v) := fun x ↦ by
    rw [pointsMap_comp, Set.range_comp, hir, pointsMap_comp, Set.preimage_comp,
      Set.image_preimage_eq_range_inter]
    rfl
  obtain ⟨g, hg⟩ := exists_yoneda_map_comp_eq B S hS hY hv ((yoneda.map i ≫ u₀) ≫ f) <| by
    rw [pointsMap_comp, Set.range_comp]
    rintro _ ⟨x, hx, rfl⟩
    exact ((hu x).1 hx).2
  refine ⟨A, C, yoneda.map i ≫ u₀, v, g, isOpenImmersion_comp B S hS _ _ hi hu₀, hv, ?_, hvd, hg⟩
  refine dense_iff_closure_eq.2 (Set.univ_subset_iff.1 (genericPoints.closure.symm.subset.trans
    (closure_mono fun x hx ↦ (hu x).2 ⟨?_, ?_⟩)))
  · exact mem_of_mem_genericPoints_of_dense
      (isOpen_range_pointsMap_of_isOpenImmersion B S hS u₀ hu₀) hu₀d hfiniteX hx
  · exact mem_of_mem_genericPoints_of_dense hvo hvd hfiniteY
      ((hbir.bijOn B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY).mapsTo hx)

/-- **Stacks 0BAC** in the site: a birational morphism `g : A ⟶ C` of schemes with finitely many
irreducible components restricts to an isomorphism between dense open subschemes. -/
private theorem exists_dense_isIso_comp_eq {A C : BigFppfOver B S hS} (g : A ⟶ C)
    [Finite (irreducibleComponents ((BigFppfOver.toScheme B S hS).obj A))]
    [Finite (irreducibleComponents ((BigFppfOver.toScheme B S hS).obj C))]
    (hg : _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map g))
    (hfin : (LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) ∧
        _root_.AlgebraicGeometry.IsReduced ((BigFppfOver.toScheme B S hS).obj C)) ∨
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    ∃ (A' C' : BigFppfOver B S hS) (i : A' ⟶ A) (j : C' ⟶ C) (g' : A' ⟶ C'),
      IsOpenImmersion B S hS (yoneda.map i) ∧ IsOpenImmersion B S hS (yoneda.map j) ∧
      DenseRange ((BigFppfOver.toScheme B S hS).map i) ∧
      DenseRange ((BigFppfOver.toScheme B S hS).map j) ∧ g' ≫ j = i ≫ g ∧ IsIso g' := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    _root_.AlgebraicGeometry.exists_dense_opens_isIso_resLE_of_isBirational (T.map g) hg hfin
  obtain ⟨A', i, hi, hir, -⟩ := exists_restrict_bigFppfOver A U
  obtain ⟨C', j, hj, hjr, hju⟩ := exists_restrict_bigFppfOver C V
  obtain ⟨g', hg'⟩ := hju (i ≫ g) <| by
    rw [T.map_comp]
    rintro _ ⟨w, rfl⟩
    exact hUV (hir.subset ⟨w, rfl⟩)
  let a := _root_.AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (T.map i) U.ι
    (by rw [hir, U.range_ι])
  let b := _root_.AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (T.map j) V.ι
    (by rw [hjr, V.range_ι])
  have hfac : T.map g' ≫ b.hom = a.hom ≫ (T.map g).resLE V U hUV := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      _root_.AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac, ← T.map_comp, hg', T.map_comp,
      _root_.AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  have : IsIso (T.map g' ≫ b.hom) := hfac ▸ inferInstance
  have : IsIso (T.map g') := IsIso.of_isIso_comp_right _ b.hom
  exact ⟨A', C', i, j, g', presheaf_yoneda_map_of_inverseImage B S hS inferInstance i hi,
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance j hj, by rwa [DenseRange, hir],
    by rwa [DenseRange, hjr], hg', isIso_of_reflects_iso g' T⟩

/-- **Stacks 0BBE**.  Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with
finitely many irreducible components, and let `f` be locally of finite type and `Y` reduced, or
`f` locally of finite presentation.  Then `f` restricts to an isomorphism between dense open
subspaces. -/
@[stacks 0BBE]
theorem exists_dense_isOpenSubspace_isIso_of_isBirational
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X) (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y)
    (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f)
    (hfin : (IsLocallyOfFiniteType B S hS f ∧
        HasEtaleLocalProperty B S hS Y
          (fun Z : Scheme.{u} ↦ _root_.AlgebraicGeometry.IsReduced Z)) ∨
      IsLocallyOfFinitePresentation B S hS f) :
    ∃ (U : Subfunctor X) (V : Subfunctor Y) (ψ : U.toFunctor ⟶ V.toFunctor),
      IsOpenSubspace B S hS U ∧ IsOpenSubspace B S hS V ∧
        DenseRange (pointsMap B S hS U.toFunctor U.ι) ∧
        DenseRange (pointsMap B S hS V.toFunctor V.ι) ∧
        ψ ≫ V.ι = U.ι ≫ f ∧ IsIso ψ := by
  obtain ⟨A, C, u, v, g, hu, hv, hud, hvd, hg⟩ :=
    exists_dense_charts B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f hbir
  have := (finite_irreducibleComponents_of_isOpenEmbedding _
    (isOpenEmbedding_comp_symm B S hS hu) hfiniteX).to_subtype
  have := (finite_irreducibleComponents_of_isOpenEmbedding _
    (isOpenEmbedding_comp_symm B S hS hv) hfiniteY).to_subtype
  have hue := presheaf_etale_of_isOpenImmersion B S hS hu
  have hve := presheaf_etale_of_isOpenImmersion B S hS hv
  obtain ⟨A', C', i, j, g', hi, hj, hid, hjd, hg', _⟩ := exists_dense_isIso_comp_eq B S hS g
    (isBirational_toScheme_map_of_charts B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hbir hu hv
      hud hvd hg)
    (hfin.imp (fun h ↦ ⟨h.1 A C u v g hue hve hg, (exists_atlas_iff_forall_etale B S hS Y
      (fun Z : Scheme.{u} ↦ _root_.AlgebraicGeometry.IsReduced Z) hY).1 h.2 C v hve⟩)
      fun h ↦ h A C u v g hue hve hg)
  have hiu := isOpenImmersion_comp B S hS _ _ hi hu
  have hjv := isOpenImmersion_comp B S hS _ _ hj hv
  have : Mono (yoneda.map i ≫ u) := mono_of_isOpenImmersion B S hS _ hiu
  have : Mono (yoneda.map j ≫ v) := mono_of_isOpenImmersion B S hS _ hjv
  refine ⟨Subfunctor.range (yoneda.map i ≫ u), Subfunctor.range (yoneda.map j ≫ v),
    inv (Subfunctor.toRange _) ≫ yoneda.map g' ≫ Subfunctor.toRange _,
    isOpenSubspace_range_of_isOpenImmersion A' _ hiu,
    isOpenSubspace_range_of_isOpenImmersion C' _ hjv, ?_, ?_, ?_, inferInstance⟩
  · rw [DenseRange, range_pointsMap_ι_range]
    exact denseRange_pointsMap_comp B S hS hid hud
  · rw [DenseRange, range_pointsMap_ι_range]
    exact denseRange_pointsMap_comp B S hS hjd hvd
  · rw [Category.assoc, Category.assoc, Subfunctor.toRange_ι, IsIso.inv_comp_eq, ← Category.assoc,
      ← Functor.map_comp, hg', Functor.map_comp, Category.assoc, hg, ← Category.assoc,
      ← Category.assoc, Subfunctor.toRange_ι]

end AlgebraicGeometry.Space

end
