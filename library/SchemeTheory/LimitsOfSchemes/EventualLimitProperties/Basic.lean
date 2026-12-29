/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualLimitProperties/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.Tags.StacksAttribute

/-!
# Cofiltered limits of schemes: the affine-local toolkit

Mathlib's `Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean` develops inverse limits of
schemes with affine transition morphisms, but it does so for a diagram `D : I ⥤ Scheme.{u}`
whose index category `I` lives in the *same* universe `u` as the schemes.  The statements about
eventual properties in such a limit are naturally universe polymorphic in the index, so this
file redevelops the part of that toolkit which is needed for them with an index category in an
arbitrary universe.

The key point is that no large colimit of rings has to exist for this: as soon as every stage of
the diagram is *affine*, the fact that `Scheme.Spec` is a reflective right adjoint makes
`Scheme.Γ` preserve the colimit of the diagram (`AlgebraicGeometry.preservesColimit_Γ`), and that
instance is already universe polymorphic.  So the affine-local statements transfer verbatim,
and affineness of the relevant stages is arranged by restricting the diagram to the preimages of
one affine open of one stage.

## Main definitions

* `AlgebraicGeometry.EventualLimit.preimageDiagram`: for an open `U` of `D i`, the diagram
  `j ↦ D_{ji}⁻¹ U` indexed by `Over i`.
* `AlgebraicGeometry.EventualLimit.preimageCone`: the cone on it with vertex the preimage of `U`
  in the limit.

## Main results

* `AlgebraicGeometry.EventualLimit.isAffine_of_isLimit`: a limit of affine schemes is affine.
* `AlgebraicGeometry.EventualLimit.isLimitPreimageCone`: `preimageCone` is a limit cone.
* `AlgebraicGeometry.EventualLimit.preimageDiagram_isAffineHom`: a diagram with affine transition
  morphisms has a diagram of preimages with affine transition morphisms.
* `AlgebraicGeometry.EventualLimit.isAffineOpen_preimage_π_app`: the preimage of an affine open
  of a stage under a limit projection is affine.

## References

* [The Stacks Project, Tag 01YT](https://stacks.math.columbia.edu/tag/01YT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

namespace EventualLimit

/-! ### Affineness of limits of affine schemes -/

/-- Two morphisms into an open subscheme agree as soon as their composites with the inclusion
of that open subscheme agree. -/
lemma hom_ext_opens {X Y : Scheme.{u}} {V : Y.Opens} {a b : X ⟶ V.toScheme}
    (h : a ≫ V.ι = b ≫ V.ι) : a = b :=
  (cancel_mono V.ι).mp h

/-- A limit of a diagram of affine schemes is affine.  Unlike the corresponding statement in
Mathlib there is no restriction on the universe of the index category: the limit cone is given,
so no large colimit of rings needs to exist. -/
lemma isAffine_of_isLimit {J : Type w} [Category.{v} J]
    (F : J ⥤ Scheme.{u}) (c : Cone F) (hc : IsLimit c)
    [∀ j, IsAffine (F.obj j)] : IsAffine c.pt := by
  let α : F ⟶ (F ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    Functor.whiskerLeft F ΓSpec.adjunction.unit
  have hα (j : J) : IsIso (α.app j) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have hc' : IsLimit ((Cone.postcompose (asIso α).hom).obj c) :=
    (IsLimit.postcomposeHomEquiv (asIso α) c).symm hc
  have hcSpec : IsLimit (Scheme.Spec.mapCone (Scheme.Γ.rightOp.mapCone c)) :=
    isLimitOfPreserves Scheme.Spec (isLimitOfPreserves Scheme.Γ.rightOp hc)
  have : IsAffine (Scheme.Spec.mapCone (Scheme.Γ.rightOp.mapCone c)).pt := by
    dsimp
    infer_instance
  exact .of_isIso (hc'.conePointUniqueUpToIso hcSpec).hom

/-! ### The diagram of preimages of an open of a stage -/

attribute [local simp] Scheme.Hom.resLE_comp_resLE

variable {I : Type w} [Category.{v} I] (D : I ⥤ Scheme.{u})

/-- Given a diagram `{ Dᵢ }` of schemes and an open `U ⊆ Dᵢ`, this is the diagram of the
preimages `{ Dⱼᵢ⁻¹ U }` indexed by the objects over `i`.  This is the universe polymorphic
version of `AlgebraicGeometry.opensDiagram`. -/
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

/-- Given a cone `c` on `D` and an open `U ⊆ Dᵢ`, this is the cone on `preimageDiagram D i U`
with vertex the preimage of `U` in `c.pt`. -/
@[simps]
noncomputable def preimageCone (c : Cone D) (i : I) (U : (D.obj i).Opens) :
    Cone (preimageDiagram D i U) where
  pt := c.π.app i ⁻¹ᵁ U
  π :=
  { app j := (c.π.app j.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, c.w])
    naturality _ _ _ :=
      hom_ext_opens (by simp [preimageDiagram, Scheme.Hom.resLE_comp_ι, c.w]) }

attribute [local instance] CategoryTheory.isConnected_of_hasTerminal

/-- The comparison morphism from `preimageCone`, pushed into the ambient diagram, to the
restriction of the ambient cone. -/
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

/-- The preimage of `U ⊆ Dᵢ` in the limit is the limit of the preimages of `U` in the stages
over `i`.  This is the universe polymorphic version of
`AlgebraicGeometry.isLimitOpensCone`. -/
noncomputable def isLimitPreimageCone (c : Cone D) (hc : IsLimit c) [IsCofiltered I]
    (i : I) (U : (D.obj i).Opens) : IsLimit (preimageCone D c i U) :=
  isLimitOfIsPullbackOfIsConnected (preimageDiagramι D i U) (preimageCone D c i U)
    (Cone.whisker (Over.forget i) c) (preimageConeι D c i U)
    (fun j => IsOpenImmersion.isPullback _ _ _ _
      ((Scheme.Hom.resLE_comp_ι (c.π.app j.left) _).symm)
      (by
        change c.π.app j.left ⁻¹ᵁ Scheme.Hom.opensRange (Scheme.Opens.ι (D.map j.hom ⁻¹ᵁ U)) =
          Scheme.Hom.opensRange (Scheme.Opens.ι (c.π.app i ⁻¹ᵁ U))
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
          ← Scheme.Hom.comp_preimage, c.w]))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)

/-- If `U` is an affine open of the stage `Dᵢ` and the transition morphisms are affine, then
every stage of `preimageDiagram D i U` is affine. -/
lemma isAffine_preimageDiagram_obj [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (i : I) {U : (D.obj i).Opens} (hU : IsAffineOpen U) (j : Over i) :
    IsAffine ((preimageDiagram D i U).obj j) :=
  hU.preimage (D.map j.hom)

/-- If the transition morphisms of `D` are closed immersions, then so are the transition
morphisms of the diagram of preimages of an open of a stage. -/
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

/-- If the transition morphisms of `D` are affine, then so are the transition morphisms of the
diagram of preimages of an open of a stage.  This is the proof of
`preimageDiagram_isClosedImmersion` verbatim, with the one difference that
`IsZariskiLocalAtTarget @IsAffineHom` is not an instance and has to be produced from
`AlgebraicGeometry.HasAffineProperty`. -/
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
  exact isAffine_of_isLimit _ _ (isLimitPreimageCone D c hc i U)

/-- The projections from a cofiltered limit of schemes with affine transition morphisms are
affine.  This is the universe polymorphic version of `AlgebraicGeometry.isAffineHom_π_app`. -/
lemma isAffineHom_π_app [IsCofiltered I]
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i : I) : IsAffineHom (c.π.app i) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
  obtain ⟨a, ha⟩ := (D.obj i).affineCover.isOpenCover_opensRange.exists_mem x
  refine ⟨_, ha, isAffineOpen_opensRange ((D.obj i).affineCover.f a), ?_⟩
  exact isAffineOpen_preimage_π_app D c hc i (isAffineOpen_opensRange _)

end EventualLimit

end AlgebraicGeometry
