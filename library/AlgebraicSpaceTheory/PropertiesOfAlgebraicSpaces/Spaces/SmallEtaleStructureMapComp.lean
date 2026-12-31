/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStructureMapComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# The structure map of a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces over `S`.  The structure map of `f
≫ g` is the composite of the structure maps of `g` and `f`, under the isomorphism `(f ≫ g)_* ≅ g_*
f_*`.

The structure map is transported to the spaces-étale sites.  There a section is determined by its
restrictions to étale charts, and pullback of functions along a composite is the composite of the
pullbacks.

## Main definitions

* `AlgebraicGeometry.Space.comparisonUnitIso`: a sheaf on the spaces-étale site is the right Kan
  extension of its restriction.
* `AlgebraicGeometry.Space.structureSharpSpaces`: the structure map on the spaces-étale site.

## Main results

* `AlgebraicGeometry.Space.spacesEtale_section_ext`: a section on the spaces-étale site is
  determined by its restrictions to étale charts.
* `AlgebraicGeometry.Space.chartBaseChangeMap_comp_chart`: the morphism of charts of a composite.
* `AlgebraicGeometry.Space.structureSharpRanSet_comp`: the composition law on sheaves of sets.
* `AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharp`: the composition law for the
  morphisms of ringed topoi.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Sections on the spaces-étale site -/

/-- If `φ ≫ ψ` is the identity, then `ψ` is a left inverse of `φ` on sections. -/
private theorem sheaf_hom_app_comp_eq_self {C : Type*} [Category C] {J : GrothendieckTopology C}
    {P Q : Sheaf J (Type u)} (φ : P ⟶ Q) (ψ : Q ⟶ P) (h : φ ≫ ψ = 𝟙 P) (U : Cᵒᵖ)
    (y : P.obj.obj U) : ψ.hom.app U (φ.hom.app U y) = y :=
  congrArg (fun m : P ⟶ P ↦ m.hom.app U y) h

section Unit

variable (X : AlgebraicSpaces B S hS)

/-- The projections of the unit of `comparisonAdjunction` are the restriction maps. -/
theorem ranProj_unit_app (A : SpacesEtale B S hS X)
    (Q : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (j : StructuredArrow (op A) (comparisonFunctor B S hS X).op)
    (q : Q.obj.obj (op A)) :
    (ranProj B S hS X A j).app ((smallEtaleComparisonRestriction B S hS X).obj Q)
        (((comparisonAdjunction B S hS X).unit.app Q).hom.app (op A) q) =
      Q.obj.map j.hom q := by
  have htri := sheaf_hom_app_comp_eq_self
    ((smallEtaleComparisonRestriction B S hS X).map ((comparisonAdjunction B S hS X).unit.app Q))
    ((comparisonAdjunction B S hS X).counit.app ((smallEtaleComparisonRestriction B S hS X).obj Q))
    ((comparisonAdjunction B S hS X).left_triangle_components Q) j.right
  have hnat := NatTrans.naturality_apply
    ((comparisonAdjunction B S hS X).unit.app Q).hom j.hom q
  exact (congrArg (fun y ↦ ((comparisonAdjunction B S hS X).counit.app
      ((smallEtaleComparisonRestriction B S hS X).obj Q)).hom.app j.right y)
    hnat).symm.trans (htri _)

/-- A sheaf on the spaces-étale site is the right Kan extension of its restriction to étale charts.
-/
noncomputable def comparisonUnitIso (Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)) :
    Q ≅ (smallEtaleComparisonRan B S hS X).obj
      ((smallEtaleComparisonRestriction B S hS X).obj Q) :=
  (smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.app Q ≪≫
    (smallEtaleComparisonRanIso B S hS X).app
      ((smallEtaleComparisonRestriction B S hS X).obj Q)

/-- The isomorphism `comparisonUnitIso` is the unit of `comparisonAdjunction`. -/
theorem comparisonUnitIso_hom (Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)) :
    (comparisonUnitIso B S hS X Q).hom = (comparisonAdjunction B S hS X).unit.app Q := by
  change (smallEtaleComparisonRestriction B S hS X).asEquivalence.toAdjunction.unit.app Q ≫
    _ = _
  exact Adjunction.unit_rightAdjointUniq_hom_app
    (smallEtaleComparisonRestriction B S hS X).asEquivalence.toAdjunction
    (comparisonAdjunction B S hS X) Q

/-- Two sections of a sheaf on the spaces-étale site are equal if their restrictions to all étale
charts are equal. -/
theorem spacesEtale_section_ext (A : SpacesEtale B S hS X)
    (Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)) {a b : Q.obj.obj (op A)}
    (h : ∀ j : StructuredArrow (op A) (comparisonFunctor B S hS X).op,
      Q.obj.map j.hom a = Q.obj.map j.hom b) :
    a = b := by
  have key : (comparisonUnitIso B S hS X Q).hom.hom.app (op A) a =
      (comparisonUnitIso B S hS X Q).hom.hom.app (op A) b := by
    rw [comparisonUnitIso_hom]
    exact ranProj_ext B S hS X A _ fun j ↦ by rw [ranProj_unit_app, ranProj_unit_app]; exact h j
  have hinv := sheaf_hom_app_comp_eq_self _ _ (comparisonUnitIso B S hS X Q).hom_inv_id (op A)
  exact ((hinv a).symm.trans (congrArg
    (fun y ↦ (comparisonUnitIso B S hS X Q).inv.hom.app (op A) y) key)).trans (hinv b)

end Unit

/-! ### The structure map on the spaces-étale site -/

section Spaces

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image of sheaves of sets on the spaces-étale sites. -/
noncomputable abbrev spacesDirectImage (f : X ⟶ Y) :
    Sheaf (SpacesEtale.topology B S hS X) (Type u) ⥤
      Sheaf (SpacesEtale.topology B S hS Y) (Type u) :=
  (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)

/-- The structure map on sheaves of sets, with values in the right Kan extension form of the direct
image. -/
noncomputable abbrev structureSharpRanSet (f : X ⟶ Y) :
    structureSetSheaf B S hS Y ⟶
      (smallEtaleDirectImageRan B S hS f).obj (structureSetSheaf B S hS X) :=
  (sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
    (structureSharpRan B S hS f)

/-- The structure map on sheaves of sets. -/
noncomputable abbrev structureSharpSet (f : X ⟶ Y) :
    structureSetSheaf B S hS Y ⟶
      (smallEtaleDirectImage B S hS f).obj (structureSetSheaf B S hS X) :=
  (sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
    (structureSharp B S hS f)

/-- The structure map is `structureSharpRanSet` followed by the comparison of the two forms of the
direct image. -/
theorem structureSharpSet_eq (f : X ⟶ Y) :
    structureSharpSet B S hS f =
      structureSharpRanSet B S hS f ≫
        (smallEtaleDirectImageRanIso B S hS f).inv.app (structureSetSheaf B S hS X) :=
  congrArg (fun m ↦ structureSharpRanSet B S hS f ≫ m)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv)

/-- The two forms of the structure map agree under the comparison of the two forms of the direct
image. -/
theorem structureSharpSet_comp_ranIso (f : X ⟶ Y) :
    structureSharpSet B S hS f ≫
        (smallEtaleDirectImageRanIso B S hS f).hom.app (structureSetSheaf B S hS X) =
      structureSharpRanSet B S hS f := by
  rw [structureSharpSet_eq, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The structure map on the spaces-étale site, in terms of the inverse of the comparison
equivalence. -/
noncomputable def structureSharpSpacesAux (f : X ⟶ Y) :
    (smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.obj
        (structureSetSheaf B S hS Y) ⟶
      (spacesDirectImage B S hS f).obj
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj
          (structureSetSheaf B S hS X)) :=
  (smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map
      (structureSharpSet B S hS f) ≫
    (smallEtaleComparisonRestriction B S hS Y).asEquivalence.unitIso.inv.app
      ((spacesDirectImage B S hS f).obj
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj
          (structureSetSheaf B S hS X)))

/-- The structure map of `f` on the spaces-étale site of `Y`. -/
noncomputable def structureSharpSpaces (f : X ⟶ Y) :
    (smallEtaleComparisonRan B S hS Y).obj (structureSetSheaf B S hS Y) ⟶
      (spacesDirectImage B S hS f).obj
        ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)) :=
  ((smallEtaleComparisonRanIso B S hS Y).inv.app (structureSetSheaf B S hS Y) ≫
      structureSharpSpacesAux B S hS f) ≫
    (spacesDirectImage B S hS f).map
      ((smallEtaleComparisonRanIso B S hS X).hom.app (structureSetSheaf B S hS X))

/-- The restriction of the inverse of the unit of the comparison equivalence is the counit. -/
theorem restriction_map_unitIso_inv (W : AlgebraicSpaces B S hS)
    (Q : Sheaf (SpacesEtale.topology B S hS W) (Type u)) :
    (smallEtaleComparisonRestriction B S hS W).map
        ((smallEtaleComparisonRestriction B S hS W).asEquivalence.unitIso.inv.app Q) =
      (smallEtaleComparisonRestriction B S hS W).asEquivalence.counitIso.hom.app
        ((smallEtaleComparisonRestriction B S hS W).obj Q) := by
  have h1 := (smallEtaleComparisonRestriction B S hS W).asEquivalence.functor_unitIso_comp Q
  have h2 : (smallEtaleComparisonRestriction B S hS W).map
        ((smallEtaleComparisonRestriction B S hS W).asEquivalence.unitIso.hom.app Q) ≫
      (smallEtaleComparisonRestriction B S hS W).map
        ((smallEtaleComparisonRestriction B S hS W).asEquivalence.unitIso.inv.app Q) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact (IsIso.inv_eq_of_hom_inv_id h2).symm.trans (IsIso.inv_eq_of_hom_inv_id h1)

/-- The restriction of the inverse of `smallEtaleComparisonRanIso`, followed by the counit of the
comparison equivalence, is the counit of `comparisonAdjunction`. -/
theorem restriction_map_ranIso_inv_comp_counitIso (W : AlgebraicSpaces B S hS)
    (F : Sheaf (SmallEtale.topology B S hS W.1) (Type u)) :
    (smallEtaleComparisonRestriction B S hS W).map
          ((smallEtaleComparisonRanIso B S hS W).inv.app F) ≫
        (smallEtaleComparisonRestriction B S hS W).asEquivalence.counitIso.hom.app F =
      (comparisonAdjunction B S hS W).counit.app F := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (smallEtaleComparisonRestriction B S hS W).asEquivalence.toAdjunction
    (comparisonAdjunction B S hS W) F
  rw [show (smallEtaleComparisonRestriction B S hS W).asEquivalence.counitIso.hom.app F =
      (smallEtaleComparisonRestriction B S hS W).map
          ((smallEtaleComparisonRanIso B S hS W).hom.app F) ≫
        (comparisonAdjunction B S hS W).counit.app F from h.symm,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The restriction of `structureSharpSpacesAux` is the structure map. -/
theorem restriction_map_structureSharpSpacesAux (f : X ⟶ Y) :
    (smallEtaleComparisonRestriction B S hS Y).map (structureSharpSpacesAux B S hS f) =
      (smallEtaleComparisonRestriction B S hS Y).asEquivalence.counitIso.hom.app
          (structureSetSheaf B S hS Y) ≫
        structureSharpSet B S hS f :=
  (CategoryTheory.Functor.map_comp _ _ _).trans
    ((congrArg (fun m ↦ (smallEtaleComparisonRestriction B S hS Y).map
        ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map
          (structureSharpSet B S hS f)) ≫ m)
      (restriction_map_unitIso_inv B S hS Y _)).trans
      ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.counitIso.hom.naturality
        (structureSharpSet B S hS f)))

/-- The restriction of `structureSharpSpaces` is the structure map. -/
theorem restriction_map_structureSharpSpaces (f : X ⟶ Y) :
    (smallEtaleComparisonRestriction B S hS Y).map (structureSharpSpaces B S hS f) =
      (comparisonAdjunction B S hS Y).counit.app (structureSetSheaf B S hS Y) ≫
        structureSharpRanSet B S hS f := by
  have e2 := congrArg
    (fun m ↦ ((smallEtaleComparisonRestriction B S hS Y).map
          ((smallEtaleComparisonRanIso B S hS Y).inv.app (structureSetSheaf B S hS Y)) ≫ m) ≫
        (smallEtaleComparisonRestriction B S hS Y).map
          ((spacesDirectImage B S hS f).map
            ((smallEtaleComparisonRanIso B S hS X).hom.app (structureSetSheaf B S hS X))))
    (restriction_map_structureSharpSpacesAux B S hS f)
  have e4 := congrArg₂ (fun p q ↦ p ≫ q)
    (restriction_map_ranIso_inv_comp_counitIso B S hS Y (structureSetSheaf B S hS Y))
    (structureSharpSet_comp_ranIso B S hS f)
  exact e2.trans e4

/-- Over an étale chart `V`, the map `structureSharpSpaces` is the structure map on sections. -/
theorem structureSharpSpaces_app_chart (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (q : ((smallEtaleComparisonRan B S hS Y).obj (structureSetSheaf B S hS Y)).obj.obj
      (op ((comparisonFunctor B S hS Y).obj V))) :
    (structureSharpSpaces B S hS f).hom.app
        (op ((comparisonFunctor B S hS Y).obj V)) q =
      structureMapApp B S hS f V
        (((comparisonAdjunction B S hS Y).counit.app
          (structureSetSheaf B S hS Y)).hom.app (op V) q) :=
  congrArg (fun m ↦ m.hom.app (op V) q) (restriction_map_structureSharpSpaces B S hS f)

end Spaces

/-! ### The composition law -/

section Comp

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The morphism `X ×_Y V ⟶ X ×_Z W` for an étale chart `V` of `Y` over `Y ×_Z W`. -/
noncomputable def chartBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op) :
    chartBaseChange B S hS f j.right.unop ⟶ chartBaseChange B S hS (f ≫ g) W :=
  (spacesBaseChange B S hS f).functor.map j.hom.unop ≫
    (spacesBaseChangeComp B S hS f g).hom.app ((comparisonFunctor B S hS Z).obj W)

/-- The morphism to `W` from an étale chart of `X` over `X ×_Y V` is the composite of the morphisms
to `V` and from `V` to `W`. -/
theorem chartBaseChangeMap_comp_chart (f : X ⟶ Y) (g : Y ⟶ Z) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op) :
    chartBaseChangeMap B S hS (f ≫ g) W
        (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom)) =
      chartBaseChangeMap B S hS f j.right.unop k ≫ chartBaseChangeMap B S hS g W j := by
  apply yoneda.map_injective
  rw [CategoryTheory.Functor.map_comp, yoneda_map_chartBaseChangeMap,
    yoneda_map_chartBaseChangeMap, yoneda_map_chartBaseChangeMap]
  have hproj : (SpacesEtale.toSpaces B S hS X).map
        ((spacesBaseChangeComp B S hS f g).hom.app
          ((comparisonFunctor B S hS Z).obj W)) ≫
      (spacesBaseChange B S hS (f ≫ g)).projection.app
        ((comparisonFunctor B S hS Z).obj W) =
      (spacesBaseChange B S hS f).projection.app
          ((spacesBaseChange B S hS g).functor.obj ((comparisonFunctor B S hS Z).obj W)) ≫
        (spacesBaseChange B S hS g).projection.app ((comparisonFunctor B S hS Z).obj W) :=
    spacesBaseChange_comp_projection B S hS f g ((comparisonFunctor B S hS Z).obj W)
  have hnat := (spacesBaseChange B S hS f).projection.naturality j.hom.unop
  have key := (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS X).map k.hom.unop ≫
      (SpacesEtale.toSpaces B S hS X).map
        ((spacesBaseChange B S hS f).functor.map j.hom.unop) ≫ m) hproj).trans
    (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS X).map k.hom.unop ≫ m ≫
      (spacesBaseChange B S hS g).projection.app
        ((comparisonFunctor B S hS Z).obj W)) hnat)
  exact congrArg (fun m ↦ m.hom) key

/-- Pullback of functions from `W` to an étale chart of `X` over `X ×_Y V` is pullback to `V`
followed by pullback to the chart. -/
theorem chartPullback_comp_chart (f : X ⟶ Y) (g : Y ⟶ Z) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (x : (structureSetSheaf B S hS Z).obj.obj (op W)) :
    chartPullback B S hS (f ≫ g) W
        (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom)) x =
      chartPullback B S hS f j.right.unop k (chartPullback B S hS g W j x) := by
  have key : Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (chartBaseChangeMap B S hS (f ≫ g) W
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom)))).op =
      Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (chartBaseChangeMap B S hS g W j)).op ≫
        Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (chartBaseChangeMap B S hS f j.right.unop k)).op := by
    rw [chartBaseChangeMap_comp_chart, CategoryTheory.Functor.map_comp, op_comp,
      CategoryTheory.Functor.map_comp]
  exact congrArg (fun φ ↦ φ x) ((congrArg (forget CommRingCat.{u}).map key).trans
    ((forget CommRingCat.{u}).map_comp _ _))

/-- The restriction of `structureSharpSpaces f` applied to the structure map of `g`, to an étale
chart `V` of `Y`, is the structure map of `f` applied to the pullback to `V`. -/
private theorem map_structureSharpSpaces_app_structureMapApp (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : SmallEtale B S hS Z.1) (x : (structureSetSheaf B S hS Z).obj.obj (op W))
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op) :
    ((spacesDirectImage B S hS f).obj
          ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))).obj.map j.hom
        ((structureSharpSpaces B S hS f).hom.app (op (chartBaseChange B S hS g W))
          (structureMapApp B S hS g W x)) =
      structureMapApp B S hS f j.right.unop (chartPullback B S hS g W j x) :=
  ((NatTrans.naturality_apply (structureSharpSpaces B S hS f).hom j.hom
      (structureMapApp B S hS g W x)).symm.trans
    (structureSharpSpaces_app_chart B S hS f j.right.unop
      (((comparisonFunctor B S hS Y).op.ran.obj (structureSetSheaf B S hS Y).obj).map
        j.hom (structureMapApp B S hS g W x)))).trans
    (congrArg (structureMapApp B S hS f j.right.unop)
      (chartProjection_structureMapApp B S hS g W j x))

/-- The composite of the structure maps on sections over `W` is the structure map of `f ≫ g`,
restricted along the isomorphism `X ×_Y (Y ×_Z W) ≅ X ×_Z W`. -/
private theorem structureSharpSpaces_app_structureMapApp (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : SmallEtale B S hS Z.1) (x : (structureSetSheaf B S hS Z).obj.obj (op W)) :
    (structureSharpSpaces B S hS f).hom.app (op (chartBaseChange B S hS g W))
        (structureMapApp B S hS g W x) =
      ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).map
        ((spacesBaseChangeComp B S hS f g).hom.app ((comparisonFunctor B S hS Z).obj W)).op
        (structureMapApp B S hS (f ≫ g) W x) := by
  refine spacesEtale_section_ext B S hS Y (chartBaseChange B S hS g W)
    ((spacesDirectImage B S hS f).obj
      ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))) fun j ↦ ?_
  refine (map_structureSharpSpaces_app_structureMapApp B S hS f g W x j).trans
    (Eq.trans ?_ (Functor.map_comp_apply
      ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj)
      ((spacesBaseChangeComp B S hS f g).hom.app ((comparisonFunctor B S hS Z).obj W)).op
      ((spacesBaseChange B S hS f).functor.map j.hom.unop).op _))
  refine ranProj_ext B S hS X (chartBaseChange B S hS f j.right.unop)
    (structureSetSheaf B S hS X) fun k ↦ ?_
  exact (((chartProjection_structureMapApp B S hS f j.right.unop k
      (chartPullback B S hS g W j x)).trans
    (chartPullback_comp_chart B S hS f g W j k x).symm).trans
    (chartProjection_structureMapApp B S hS (f ≫ g) W _ x).symm).trans
    (ranProj_map B S hS X (chartBaseChangeComp B S hS f g W j) _ k _).symm

/-- The composition law for the structure map on sheaves of sets, with values in the right Kan
extension form of the direct image. -/
theorem structureSharpRanSet_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSharpRanSet B S hS g ≫
        (smallEtaleComparisonRestriction B S hS Z).map
          ((spacesDirectImage B S hS g).map (structureSharpSpaces B S hS f) ≫
            (spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app
              ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))) =
      structureSharpRanSet B S hS (f ≫ g) := by
  refine Sheaf.hom_ext_sections fun W x ↦ ?_
  let P := (comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj
  let i := (spacesBaseChangeComp B S hS f g).app ((comparisonFunctor B S hS Z).obj W.unop)
  have hi : i.hom.op ≫ i.inv.op = 𝟙 _ := by rw [← op_comp, Iso.inv_hom_id, op_id]
  exact (congrArg (fun y ↦ P.map i.inv.op y)
    (structureSharpSpaces_app_structureMapApp B S hS f g W.unop x)).trans
    ((Functor.map_comp_apply P i.hom.op i.inv.op _).symm.trans
      ((congrArg (fun k ↦ P.map k (structureMapApp B S hS (f ≫ g) W.unop x)) hi).trans
        (Functor.map_id_apply P _ _)))

/-- The composite of the structure maps of the ringed topoi, on sheaves of sets, is the restriction
of the composite on the spaces-étale sites. -/
theorem forgetRing_comp_structure_formula (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleDirectImageRanIso B S hS g).inv.app (structureSetSheaf B S hS Y) ≫
        (smallEtaleRingedToposHom B S hS g).toToposHom.pushforward.map
          (structureSharpSet B S hS f) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) ≫
        (smallEtaleDirectImageRanIso B S hS (f ≫ g)).hom.app (structureSetSheaf B S hS X) =
      (smallEtaleComparisonRestriction B S hS Z).map
        ((spacesDirectImage B S hS g).map (structureSharpSpaces B S hS f) ≫
          (spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app
            ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))) :=
  congrArg (fun m ↦ (smallEtaleComparisonRestriction B S hS Z).map
      ((spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRanIso B S hS Y).inv.app (structureSetSheaf B S hS Y)) ≫
        (spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map
            (structureSharpSet B S hS f)) ≫
        (spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.unitIso.inv.app
            ((spacesDirectImage B S hS f).obj
              ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj
                (structureSetSheaf B S hS X)))) ≫ m))
    ((spacesBaseChangePushforwardCompTypeU B S hS f g).hom.naturality
      ((smallEtaleComparisonRanIso B S hS X).hom.app (structureSetSheaf B S hS X))).symm

/-- The structure map of the morphism of ringed topoi is `structureSharpSet` on sheaves of sets. -/
theorem forgetRing_map_fSharp {W W' : AlgebraicSpaces B S hS} (h : W ⟶ W') :
    (smallEtaleRingedTopos B S hS W').forgetRing.map
        (smallEtaleRingedToposHom B S hS h).fSharp =
      structureSharpSet B S hS h :=
  congrArg (fun m ↦ (sheafCompose (SmallEtale.topology B S hS W'.1) (forget RingCat.{u})).map m)
    (forgetCommRingSheaf_map_fSharp B S hS h)

/-- The composite of the structure maps in terms of the right Kan extension form. -/
theorem structureSharpSet_comp_formula (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSharpSet B S hS g ≫
        (smallEtaleRingedToposHom B S hS g).toToposHom.pushforward.map
          (structureSharpSet B S hS f) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) ≫
        (smallEtaleDirectImageRanIso B S hS (f ≫ g)).hom.app (structureSetSheaf B S hS X) =
      structureSharpRanSet B S hS g ≫
        (smallEtaleComparisonRestriction B S hS Z).map
          ((spacesDirectImage B S hS g).map (structureSharpSpaces B S hS f) ≫
            (spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app
              ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))) := by
  rw [structureSharpSet_eq B S hS g]
  exact congrArg (fun m ↦ structureSharpRanSet B S hS g ≫ m)
    (forgetRing_comp_structure_formula B S hS f g)

/-- The structure map of the composite of the morphisms of ringed topoi of `f` and `g` is the
structure map of `f ≫ g`, under the isomorphism of the direct images. -/
@[stacks 03G8 "compatibility with composition"]
theorem smallEtaleRingedToposHom_comp_fSharp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((smallEtaleRingedToposHom B S hS g).comp
        (smallEtaleRingedToposHom B S hS f)).fSharp ≫
        (smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app
          (smallEtaleRingedTopos B S hS X).O =
      (smallEtaleRingedToposHom B S hS (f ≫ g)).fSharp := by
  apply (smallEtaleRingedTopos B S hS Z).forgetRing.map_injective
  have h1 := RingedToposHom.comp_fSharp_forget
    (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f)
  have h2 : (smallEtaleRingedTopos B S hS Z).forgetRing.map
      ((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app
        (smallEtaleRingedTopos B S hS X).O) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) :=
    underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
      (SmallEtale.topology B S hS Z.1) _ (smallToposMorphismTypeUComp B S hS f g)
  refine Eq.trans ((CategoryTheory.Functor.map_comp _ _ _).trans
    (congrArg₂ (fun p q ↦ p ≫ q)
      (h1.trans (congrArg₂ (fun p q ↦ p ≫ q) (forgetRing_map_fSharp B S hS g)
        (congrArg (fun m ↦ (smallEtaleRingedToposHom B S hS g).toToposHom.pushforward.map m)
          (forgetRing_map_fSharp B S hS f)))) h2)) ?_
  refine Eq.trans ?_ (forgetRing_map_fSharp B S hS (f ≫ g)).symm
  refine (Iso.cancel_iso_hom_right _ _
    ((smallEtaleDirectImageRanIso B S hS (f ≫ g)).app
      (structureSetSheaf B S hS X))).mp ?_
  refine Eq.trans ?_ (structureSharpSet_comp_ranIso B S hS (f ≫ g)).symm
  refine Eq.trans (Category.assoc _ _ _) (Eq.trans (Category.assoc _ _ _) ?_)
  exact (structureSharpSet_comp_formula B S hS f g).trans
    (structureSharpRanSet_comp B S hS f g)

end Comp

end AlgebraicGeometry.Space

end
