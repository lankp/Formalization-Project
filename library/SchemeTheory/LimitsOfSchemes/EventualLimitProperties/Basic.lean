/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualLimitProperties/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected

/-!
# Cofiltered limits of schemes: preimages of an open of a stage

For a diagram `D` of schemes indexed by a category in any universe, the preimages of an open of one
stage form a diagram over the later stages, with limit the preimage in the limit of `D`. The
projections of a cofiltered limit with affine transition morphisms are affine.

## Main definitions

* `AlgebraicGeometry.EventualLimit.preimageDiagram`: for an open `U` of `D i`, the diagram
  `j ↦ D_{ji}⁻¹ U` over `Over i`.
* `AlgebraicGeometry.EventualLimit.preimageCone`: the cone on it with vertex the preimage of `U` in
  the limit.

## Main results

* `AlgebraicGeometry.EventualLimit.isLimitPreimageCone`: `preimageCone` is a limit cone.
* `AlgebraicGeometry.EventualLimit.isAffineHom_π_app`: the projections of the limit are affine.

## References

* [Stacks Project, Tag 01YT](https://stacks.math.columbia.edu/tag/01YT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- The image in `X` of an open of `U` contained in the copy of `W ≤ U` is `W`. -/
lemma Scheme.Opens.image_preimage_ι {X : Scheme.{u}} {U W : X.Opens} (h : W ≤ U) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.2 h]

namespace EventualLimit

/-! ### Affineness of limits of affine schemes -/

/-- Two morphisms into an open subscheme agree as soon as their composites with the inclusion of
that open subscheme agree. -/
lemma hom_ext_opens {X Y : Scheme.{u}} {V : Y.Opens} {a b : X ⟶ V.toScheme}
    (h : a ≫ V.ι = b ≫ V.ι) : a = b :=
  (cancel_mono V.ι).mp h

/-! ### The diagram of preimages of an open of a stage -/

attribute [local simp] Scheme.Hom.resLE_comp_resLE

variable {I : Type w} [Category.{v} I] (D : I ⥤ Scheme.{u})

/-- For a diagram `{ Dᵢ }` of schemes and an open `U ⊆ Dᵢ`, the diagram of the preimages
`{ Dⱼᵢ⁻¹ U }` over the objects over `i`: `AlgebraicGeometry.opensDiagram` for any index universe. -/
@[simps]
noncomputable def preimageDiagram (i : I) (U : (D.obj i).Opens) : Over i ⥤ Scheme.{u} where
  obj j := D.map j.hom ⁻¹ᵁ U
  map {j k} g := (D.map g.left).resLE _ _
    (by rw [← Scheme.Hom.comp_preimage, ← D.map_comp, Over.w g])
  map_id _ := hom_ext_opens (by simp [Scheme.Hom.resLE_comp_ι])
  map_comp _ _ := hom_ext_opens (by simp [Scheme.Hom.resLE_comp_ι])

/-- The inclusion of `preimageDiagram` into the original diagram. -/
noncomputable def preimageDiagramι (i : I) (U : (D.obj i).Opens) :
    preimageDiagram D i U ⟶ Over.forget i ⋙ D where
  app _ := Scheme.Opens.ι _
  naturality _ _ _ := Scheme.Hom.resLE_comp_ι _ _

/-- Each component of `preimageDiagramι` is an open immersion. -/
instance (i : I) (U : (D.obj i).Opens) (j : Over i) :
    IsOpenImmersion ((preimageDiagramι D i U).app j) :=
  inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι _))

/-- Given a cone `c` on `D` and an open `U ⊆ Dᵢ`, this is the cone on `preimageDiagram D i U` with
vertex the preimage of `U` in `c.pt`. -/
@[simps]
noncomputable def preimageCone (c : Cone D) (i : I) (U : (D.obj i).Opens) :
    Cone (preimageDiagram D i U) where
  pt := c.π.app i ⁻¹ᵁ U
  π :=
  { app j := (c.π.app j.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, c.w])
    naturality _ _ _ :=
      hom_ext_opens (by simp [preimageDiagram, Scheme.Hom.resLE_comp_ι, c.w]) }

attribute [local instance] CategoryTheory.isConnected_of_hasTerminal

/-- The comparison morphism from `preimageCone`, pushed into the ambient diagram, to the restriction
of the ambient cone. -/
@[simps]
noncomputable def preimageConeι (c : Cone D) (i : I) (U : (D.obj i).Opens) :
    (Cone.postcompose (preimageDiagramι D i U)).obj (preimageCone D c i U) ⟶
      Cone.whisker (Over.forget i) c where
  hom := (c.π.app i ⁻¹ᵁ U).ι
  w j := (Scheme.Hom.resLE_comp_ι (c.π.app j.left) _).symm

/-- The morphism of cone points underlying `preimageConeι` is an open immersion. -/
instance (c : Cone D) (i : I) (U : (D.obj i).Opens) :
    IsOpenImmersion (preimageConeι D c i U).hom :=
  inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι _))

/-- The preimage of `U ⊆ Dᵢ` in the limit is the limit of the preimages of `U` in the stages over
`i`: `AlgebraicGeometry.isLimitOpensCone` for any index universe. -/
noncomputable def isLimitPreimageCone (c : Cone D) (hc : IsLimit c) [IsCofiltered I]
    (i : I) (U : (D.obj i).Opens) : IsLimit (preimageCone D c i U) :=
  isLimitOfIsPullbackOfIsConnected (preimageDiagramι D i U) (preimageCone D c i U)
    (Cone.whisker (Over.forget i) c) (preimageConeι D c i U)
    (fun j ↦ IsOpenImmersion.isPullback _ _ _ _
      ((Scheme.Hom.resLE_comp_ι (c.π.app j.left) _).symm)
      (by
        change c.π.app j.left ⁻¹ᵁ Scheme.Hom.opensRange (Scheme.Opens.ι (D.map j.hom ⁻¹ᵁ U)) =
          Scheme.Hom.opensRange (Scheme.Opens.ι (c.π.app i ⁻¹ᵁ U))
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
          ← Scheme.Hom.comp_preimage, c.w]))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)

/-- If `U` is an affine open of the stage `Dᵢ` and the transition morphisms are affine, then every
stage of `preimageDiagram D i U` is affine. -/
lemma isAffine_preimageDiagram_obj [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (i : I) {U : (D.obj i).Opens} (hU : IsAffineOpen U) (j : Over i) :
    IsAffine ((preimageDiagram D i U).obj j) :=
  hU.preimage (D.map j.hom)

/-- If the transition morphisms of `D` are closed immersions, then so are the transition morphisms
of the diagram of preimages of an open of a stage. -/
instance preimageDiagram_isClosedImmersion
    [∀ {i j : I} (g : i ⟶ j), IsClosedImmersion (D.map g)]
    (i : I) (U : (D.obj i).Opens) {j k : Over i} (g : j ⟶ k) :
    IsClosedImmersion ((preimageDiagram D i U).map g) := by
  have h : D.map j.hom ⁻¹ᵁ U = D.map g.left ⁻¹ᵁ (D.map k.hom ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← D.map_comp, Over.w g]
  change IsClosedImmersion ((D.map g.left).resLE (D.map k.hom ⁻¹ᵁ U) (D.map j.hom ⁻¹ᵁ U) _)
  rw [Scheme.Hom.resLE_congr (D.map g.left) _ rfl h (@IsClosedImmersion),
    Scheme.Hom.resLE_eq_morphismRestrict]
  exact IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _

/-- If the transition morphisms of `D` are affine, so are those of the diagram of preimages of an
open of a stage. -/
instance preimageDiagram_isAffineHom
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (i : I) (U : (D.obj i).Opens) {j k : Over i} (g : j ⟶ k) :
    IsAffineHom ((preimageDiagram D i U).map g) := by
  have : IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have h : D.map j.hom ⁻¹ᵁ U = D.map g.left ⁻¹ᵁ (D.map k.hom ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← D.map_comp, Over.w g]
  change IsAffineHom ((D.map g.left).resLE (D.map k.hom ⁻¹ᵁ U) (D.map j.hom ⁻¹ᵁ U) _)
  rw [Scheme.Hom.resLE_congr (D.map g.left) _ rfl h (@IsAffineHom),
    Scheme.Hom.resLE_eq_morphismRestrict]
  exact IsZariskiLocalAtTarget.restrict (P := @IsAffineHom) inferInstance _

/-- The preimage of an affine open of a stage under a limit projection is affine. -/
lemma isAffineOpen_preimage_π_app [IsCofiltered I]
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i : I) {U : (D.obj i).Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (c.π.app i ⁻¹ᵁ U) := by
  have := isAffine_preimageDiagram_obj D i hU
  exact Scheme.isAffine_of_isLimit _ (isLimitPreimageCone D c hc i U)

/-- The projections from a cofiltered limit of schemes with affine transition morphisms are affine:
`AlgebraicGeometry.isAffineHom_π_app` for any index universe. -/
lemma isAffineHom_π_app [IsCofiltered I]
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i : I) : IsAffineHom (c.π.app i) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨a, ha⟩ := (D.obj i).affineCover.isOpenCover_opensRange.exists_mem x
  refine ⟨_, ha, isAffineOpen_opensRange ((D.obj i).affineCover.f a), ?_⟩
  exact isAffineOpen_preimage_π_app D c hc i (isAffineOpen_opensRange _)

end EventualLimit

/-- The copy inside `U` of an open `W` contained in `U` is quasi-compact when `W` is. -/
lemma isCompact_preimage_ι {X : Scheme.{u}} {U W : X.Opens} (h : W ≤ U)
    (hW : IsCompact W.1) : IsCompact ((U.ι ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme) := by
  rw [U.ι.isOpenEmbedding.isEmbedding.isCompact_iff, Scheme.Hom.coe_preimage,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_eq_left.2 h]
  exact hW

end AlgebraicGeometry
