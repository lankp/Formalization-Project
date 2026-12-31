/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSharpBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp

/-!
# Étale base change for the homomorphism of structure sheaves

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleSetRestrictionConjMate`: the mate of
  `smallEtaleSetRestrictionConjIso`.
* `AlgebraicGeometry.Space.modulePushforwardEtaleBaseChangeIso`: Étale base change for the direct
  image of modules.

## Main results

* `AlgebraicGeometry.Space.smallEtaleSetRestrictionConjIso_inv_app`: the inverse of
  `smallEtaleSetRestrictionConjIso` is the restriction of the counit of the equivalence of charts
  and étale spaces.
* `AlgebraicGeometry.Space.smallEtaleSetRestrictionConjMate_counit`: the mate
  `smallEtaleSetRestrictionConjMate` is compatible with the counits.
* `AlgebraicGeometry.Space.counitIso_app_injective`: the counit of the equivalence of charts and
  étale spaces is injective on sections.
* `AlgebraicGeometry.Space.counitIso_hom_app_structureSharpSet`: the values of the homomorphism of
  structure sheaves on the charts over a base change.
* `AlgebraicGeometry.Space.spacesEtaleBaseChangeSquare_inclusion`: the isomorphism
  `spacesEtaleBaseChangeSquare` is the Beck–Chevalley isomorphism of the cartesian square.
* `AlgebraicGeometry.Space.spacesEtaleBaseChangeSquare_projection`: the isomorphism
  `spacesEtaleBaseChangeSquare` is compatible with the projections.
* `AlgebraicGeometry.Space.chartBaseChangeMap_baseChangeSquare`: the morphism of charts of an arrow
  to a base change is the same for the two sides of the cartesian square.
* `AlgebraicGeometry.Space.chartPullback_baseChangeSquare`: the inverse image of regular functions
  on charts is the same for the two sides of the cartesian square.
* `AlgebraicGeometry.Space.spacesSetPushforwardBaseChangeIso_hom_app`: the value of
  `spacesSetPushforwardBaseChangeIso` on a section.
* `AlgebraicGeometry.Space.smallEtaleSetPushforwardBaseChangeIso_hom_app`: the value of
  `smallEtaleSetPushforwardBaseChangeIso` on a section.
* `AlgebraicGeometry.Space.structureSharpSet_comp_smallEtaleSetPushforwardBaseChangeIso`: the
  homomorphisms of structure sheaves are compatible with étale base change, as morphisms of sheaves
  of sets.
* `AlgebraicGeometry.Space.ringSheafMap_etaleStructureRingIso_inv`: the inverse of
  `etaleStructureRingIso` is the identity on sheaves of sets.
* `AlgebraicGeometry.Space.ringSheafMap_etaleBaseChangeRingComparison_inv`: the inverse of
  `etaleBaseChangeRingComparison` is the identity on sheaves of sets.
* `AlgebraicGeometry.Space.ringSheafMap_baseChangeStructureSharp`: on sheaves of sets,
  `baseChangeStructureSharp` is the homomorphism of structure sheaves of `f'`.
* `AlgebraicGeometry.Space.baseChangeStructureSharp_comp_baseChangeRingMap`: the homomorphisms of
  structure sheaves are compatible with étale base change.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of a sheaf on étale spaces over `U` to the charts of `U`. -/
local notation "Res(" U ")" => smallEtaleComparisonRestriction B S hS U

/-- The equivalence of the sheaves on étale spaces over `U` and on the charts of `U`. -/
local notation "Eqv(" U ")" =>
  Functor.asEquivalence (smallEtaleComparisonRestriction B S hS U)

/-! ### Restriction of sheaves of sets as a conjugate, on sections -/

section Conj

/-- If `a ≫ b = 𝟙 X`, then `F.map a ≫ F.map b = 𝟙 (F.obj X)`. -/
private theorem map_comp_map_eq_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b = 𝟙 X) : F.map a ≫ F.map b = 𝟙 (F.obj X) := by
  rw [← F.map_comp, h, F.map_id]

variable {U V : AlgebraicSpaces B S hS}

/-- The inverse of `smallEtaleSetRestrictionConjIso` is the restriction of the counit of the
equivalence of charts and étale spaces. -/
theorem smallEtaleSetRestrictionConjIso_inv_app (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (P : Sheaf (SmallEtale.topology B S hS V.1) (Type u)) :
    (smallEtaleSetRestrictionConjIso B S hS h hh).inv.app P =
      (smallEtaleSetRestriction B S hS h hh).map
        (Eqv(V).counitIso.hom.app P) := rfl

/-- The mate of `smallEtaleSetRestrictionConjIso`. -/
noncomputable def smallEtaleSetRestrictionConjMate (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (P : Sheaf (SmallEtale.topology B S hS V.1) (Type u)) :
    Eqv(U).inverse.obj
        ((smallEtaleSetRestriction B S hS h hh).obj P) ⟶
      (spacesEtaleSetRestriction B S hS h hh).obj
        (Eqv(V).inverse.obj P) :=
  Eqv(U).inverse.map
      ((smallEtaleSetRestrictionConjIso B S hS h hh).hom.app P) ≫
    Eqv(U).unitIso.inv.app
      ((spacesEtaleSetRestriction B S hS h hh).obj
        (Eqv(V).inverse.obj P))

/-- The mate `smallEtaleSetRestrictionConjMate` is compatible with the counits. -/
theorem smallEtaleSetRestrictionConjMate_counit (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (P : Sheaf (SmallEtale.topology B S hS V.1) (Type u)) :
    Res(U).map
          (smallEtaleSetRestrictionConjMate B S hS h hh P) ≫
        (smallEtaleSetRestriction B S hS h hh).map
          (Eqv(V).counitIso.hom.app P) =
      Eqv(U).counitIso.hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj P) := by
  let ψ := (smallEtaleSetRestrictionConjIso B S hS h hh).hom.app P
  let Z := (spacesEtaleSetRestriction B S hS h hh).obj (Eqv(V).inverse.obj P)
  let κ := (smallEtaleSetRestriction B S hS h hh).map (Eqv(V).counitIso.hom.app P)
  have hψ : ψ ≫ κ = 𝟙 ((smallEtaleSetRestriction B S hS h hh).obj P) :=
    map_comp_map_eq_id (smallEtaleSetRestriction B S hS h hh)
      (Eqv(V).counitIso.inv_hom_id_app P)
  have h₁ : Res(U).map (smallEtaleSetRestrictionConjMate B S hS h hh P) =
      Eqv(U).counitIso.hom.app _ ≫ ψ :=
    (Res(U).map_comp (Eqv(U).inverse.map ψ) (Eqv(U).unitIso.inv.app Z)).trans
      ((congrArg (fun m ↦ Res(U).map (Eqv(U).inverse.map ψ) ≫ m)
        (restriction_map_unitIso_inv B S hS U Z)).trans (Eqv(U).counitIso.hom.naturality ψ))
  exact (congrArg (fun m ↦ m ≫ κ) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (fun m ↦ Eqv(U).counitIso.hom.app _ ≫ m) hψ).trans (Category.comp_id _)))

end Conj

/-- The counit of the equivalence of charts and étale spaces is injective on sections. -/
theorem counitIso_app_injective (X : AlgebraicSpaces B S hS)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (T : (SmallEtale B S hS X.1)ᵒᵖ)
    {a b : (Res(X).obj
        (Eqv(X).inverse.obj P)).obj.obj T}
    (hab : (Eqv(X).counitIso.hom.app
          P).hom.app T a =
        (Eqv(X).counitIso.hom.app
          P).hom.app T b) :
    a = b := by
  have h1 : ∀ y, (Eqv(X).counitIso.inv.app
        P).hom.app T
      ((Eqv(X).counitIso.hom.app
        P).hom.app T y) = y := fun y ↦
    congrArg (fun m ↦ m.hom.app T y)
      (Eqv(X).counitIso.hom_inv_id_app P)
  exact ((h1 a).symm.trans (congrArg
    (fun y ↦ (Eqv(X).counitIso.inv.app
      P).hom.app T y) hab)).trans (h1 b)

/-! ### The chart projections of the structure map -/

/-- The counit of the equivalence of charts and étale spaces in terms of the right Kan extension. -/
private theorem counitIso_hom_app_map_ranIso_inv {U : AlgebraicSpaces B S hS}
    (O : Sheaf (SmallEtale.topology B S hS U.1) (Type u)) {T : (SpacesEtale B S hS U)ᵒᵖ}
    (j : StructuredArrow T (comparisonFunctor B S hS U).op)
    (y : ((smallEtaleComparisonRan B S hS U).obj O).obj.obj T) :
    (Eqv(U).counitIso.hom.app O).hom.app j.right ((Eqv(U).inverse.obj O).obj.map j.hom
        (((smallEtaleComparisonRanIso B S hS U).inv.app O).hom.app T y)) =
      ((comparisonAdjunction B S hS U).counit.app O).hom.app j.right
        (((smallEtaleComparisonRan B S hS U).obj O).obj.map j.hom y) := by
  have h₁ : (Eqv(U).inverse.obj O).obj.map j.hom
        (((smallEtaleComparisonRanIso B S hS U).inv.app O).hom.app T y) =
      ((smallEtaleComparisonRanIso B S hS U).inv.app O).hom.app
        ((comparisonFunctor B S hS U).op.obj j.right)
        (((smallEtaleComparisonRan B S hS U).obj O).obj.map j.hom y) :=
    (NatTrans.naturality_apply _ j.hom _).symm
  have h₂ : (Eqv(U).counitIso.hom.app O).hom.app j.right
        (((smallEtaleComparisonRanIso B S hS U).inv.app O).hom.app
          ((comparisonFunctor B S hS U).op.obj j.right)
          (((smallEtaleComparisonRan B S hS U).obj O).obj.map j.hom y)) =
      ((comparisonAdjunction B S hS U).counit.app O).hom.app j.right
        (((smallEtaleComparisonRan B S hS U).obj O).obj.map j.hom y) :=
    congrArg (fun m ↦ m.hom.app j.right
        (((smallEtaleComparisonRan B S hS U).obj O).obj.map j.hom y))
      (restriction_map_ranIso_inv_comp_counitIso B S hS U O)
  exact (congrArg (fun z ↦ (Eqv(U).counitIso.hom.app O).hom.app j.right z) h₁).trans h₂

/-- The values of the homomorphism of structure sheaves on the charts over a base change. -/
theorem counitIso_hom_app_structureSharpSet {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (W : SmallEtale B S hS V.1)
    (j : StructuredArrow (op (chartBaseChange B S hS h W)) (comparisonFunctor B S hS U).op)
    (x : (structureSetSheaf B S hS V).obj.obj (op W)) :
    (Eqv(U).counitIso.hom.app
          (structureSetSheaf B S hS U)).hom.app j.right
        ((Eqv(U).inverse.obj
            (structureSetSheaf B S hS U)).obj.map j.hom
          ((structureSharpSet B S hS h).hom.app (op W) x)) =
      chartPullback B S hS h W j x := by
  have h₀ : (structureSharpSet B S hS h).hom.app (op W) x =
      ((smallEtaleComparisonRanIso B S hS U).inv.app (structureSetSheaf B S hS U)).hom.app
        (op (chartBaseChange B S hS h W)) (structureMapApp B S hS h W x) :=
    congrArg (fun m ↦ m.hom.app (op W) x) (structureSharpSet_eq B S hS h)
  refine Eq.trans ?_ (chartProjection_structureMapApp B S hS h W j x)
  rw [h₀]
  exact counitIso_hom_app_map_ranIso_inv B S hS (structureSetSheaf B S hS U) j _

/-! ### The Beck-Chevalley square and the chart morphisms -/

section Square

variable {X X' Y Y' : AlgebraicSpaces B S hS}
    (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The isomorphism `spacesEtaleBaseChangeSquare` is the Beck–Chevalley isomorphism of the cartesian
square. -/
theorem spacesEtaleBaseChangeSquare_inclusion (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (W : SpacesEtale B S hS Y') :
    (SpacesEtale.inclusion B S hS X).map
        ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app W) =
      (Over.beckChevalleyIso sq).hom.app ((SpacesEtale.inclusion B S hS Y').obj W) :=
  (SpacesEtale.inclusion B S hS X).map_preimage _

/-- The isomorphism `spacesEtaleBaseChangeSquare` is compatible with the projections. -/
theorem spacesEtaleBaseChangeSquare_projection (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (W : SpacesEtale B S hS Y') :
    (SpacesEtale.toSpaces B S hS X).map
          ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app W) ≫
        (spacesBaseChange B S hS f).projection.app
          ((spacesEtalePostcomp B S hS g hg).obj W) =
      (spacesBaseChange B S hS f').projection.app W := by
  have h2 := congrArg (fun m ↦ m.left)
    (spacesEtaleBaseChangeSquare_inclusion B S hS i f' f g sq hg W)
  simp only [Over.beckChevalleyIso, NatIso.ofComponents_hom_app, Over.beckChevalleyObjIso,
    Over.isoMk_hom_left] at h2
  refine Eq.trans (congrArg (fun m ↦ m ≫ (spacesBaseChange B S hS f).projection.app
    ((spacesEtalePostcomp B S hS g hg).obj W)) h2) ?_
  exact IsPullback.isoPullback_hom_fst _

/-- The morphism of charts of an arrow to a base change is the same for the two sides of the
cartesian square. -/
theorem chartBaseChangeMap_baseChangeSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom) (V : SmallEtale B S hS Y'.1)
    (k : StructuredArrow (op (chartBaseChange B S hS f' V))
      (comparisonFunctor B S hS X').op) :
    chartBaseChangeMap B S hS f ((smallEtalePostcomp B S hS g hg).obj V)
        (StructuredArrow.mk (Y := op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
          ((spacesEtalePostcomp B S hS i hi).map k.hom.unop ≫
            (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
              ((comparisonFunctor B S hS Y').obj V)).op) =
      chartBaseChangeMap B S hS f' V k := by
  have key : (SpacesEtale.toSpaces B S hS X).map
          ((spacesEtalePostcomp B S hS i hi).map k.hom.unop ≫
            (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
              ((comparisonFunctor B S hS Y').obj V)) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj ((smallEtalePostcomp B S hS g hg).obj V)) =
      (SpacesEtale.toSpaces B S hS X').map k.hom.unop ≫
        (spacesBaseChange B S hS f').projection.app
          ((comparisonFunctor B S hS Y').obj V) := by
    refine Eq.trans (congrArg (fun m ↦ m ≫ (spacesBaseChange B S hS f).projection.app
        ((comparisonFunctor B S hS Y).obj ((smallEtalePostcomp B S hS g hg).obj V)))
      ((SpacesEtale.toSpaces B S hS X).map_comp
        ((spacesEtalePostcomp B S hS i hi).map k.hom.unop)
        ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
          ((comparisonFunctor B S hS Y').obj V)))) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    exact congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS X).map
        ((spacesEtalePostcomp B S hS i hi).map k.hom.unop) ≫ m)
      (spacesEtaleBaseChangeSquare_projection B S hS i f' f g sq hg
        ((comparisonFunctor B S hS Y').obj V))
  exact yoneda.map_injective ((yoneda_map_chartBaseChangeMap B S hS f _ _).trans
    ((congrArg (fun m ↦ m.hom) key).trans (yoneda_map_chartBaseChangeMap B S hS f' V k).symm))

/-- The inverse image of regular functions on charts is the same for the two sides of the cartesian
square. -/
theorem chartPullback_baseChangeSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom) (V : SmallEtale B S hS Y'.1)
    (k : StructuredArrow (op (chartBaseChange B S hS f' V))
      (comparisonFunctor B S hS X').op)
    (x : (structureSetSheaf B S hS Y').obj.obj (op V)) :
    chartPullback B S hS f ((smallEtalePostcomp B S hS g hg).obj V)
        (StructuredArrow.mk (Y := op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
          ((spacesEtalePostcomp B S hS i hi).map k.hom.unop ≫
            (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
              ((comparisonFunctor B S hS Y').obj V)).op) x =
      chartPullback B S hS f' V k x :=
  congrArg (fun m ↦ ((forget CommRingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op)) x)
    (chartBaseChangeMap_baseChangeSquare B S hS i f' f g sq hg hi V k)

end Square

/-! ### The base change isomorphism on sections -/

section BaseChange

variable {X X' Y Y' : AlgebraicSpaces B S hS}
    (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The value of `spacesSetPushforwardBaseChangeIso` on a section. -/
theorem spacesSetPushforwardBaseChangeIso_hom_app (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (Z : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (W : SpacesEtale B S hS Y')
    (z : ((spacesEtaleSetRestriction B S hS i
            (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
          spacesSetBaseChange B S hS f').obj Z).obj.obj (op W)) :
    ((spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app Z).hom.app (op W) z =
      Z.obj.map ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).inv.app W).op z := rfl

/-- The last two factors of `smallEtaleSetPushforwardBaseChangeIso` are inverse to each other. -/
theorem smallEtaleSetRestrictionConjIso_unit_cancel (hg : IsEtale B S hS g.hom)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (spacesEtaleSetRestriction B S hS g hg ⋙
          Res(Y')).map
        (Eqv(Y).unitIso.hom.app
          ((spacesSetBaseChange B S hS f).obj
            (Eqv(X).inverse.obj P))) ≫
      (smallEtaleSetRestrictionConjIso B S hS g hg).inv.app
        ((smallEtaleDirectImage B S hS f).obj P) =
    𝟙 ((smallEtaleDirectImage B S hS f ⋙ smallEtaleSetRestriction B S hS g hg).obj P) := by
  refine Eq.trans (congrArg (fun m ↦
      (spacesEtaleSetRestriction B S hS g hg ⋙
            Res(Y')).map
          (Eqv(Y).unitIso.hom.app
            ((spacesSetBaseChange B S hS f).obj
              (Eqv(X).inverse.obj P))) ≫ m)
    (smallEtaleSetRestrictionConjIso_inv_app B S hS g hg
      ((smallEtaleDirectImage B S hS f).obj P))) ?_
  exact map_comp_map_eq_id (smallEtaleSetRestriction B S hS g hg)
    (Eqv(Y).functor_unitIso_comp
      ((spacesSetBaseChange B S hS f).obj
        (Eqv(X).inverse.obj P)))

/-- The isomorphism `smallEtaleSetPushforwardBaseChangeIso` as the composition of its five factors.
-/
theorem smallEtaleSetPushforwardBaseChangeIso_hom_app_split (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app P =
      ((smallEtaleDirectImage B S hS f').map
            ((smallEtaleSetRestrictionConjIso B S hS i hi).hom.app P) ≫
          (spacesSetBaseChange B S hS f' ⋙
              Res(Y')).map
            (Eqv(X').unitIso.inv.app
              ((spacesEtaleSetRestriction B S hS i hi).obj
                (Eqv(X).inverse.obj P))) ≫
          Res(Y').map
            ((spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app
              (Eqv(X).inverse.obj P))) ≫
        ((spacesEtaleSetRestriction B S hS g hg ⋙
              Res(Y')).map
            (Eqv(Y).unitIso.hom.app
              ((spacesSetBaseChange B S hS f).obj
                (Eqv(X).inverse.obj P))) ≫
          (smallEtaleSetRestrictionConjIso B S hS g hg).inv.app
            ((smallEtaleDirectImage B S hS f).obj P)) := rfl

/-- The value of `smallEtaleSetPushforwardBaseChangeIso` on a section. -/
theorem smallEtaleSetPushforwardBaseChangeIso_hom_app (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y'.1)
    (w : ((smallEtaleSetRestriction B S hS i hi ⋙
        smallEtaleDirectImage B S hS f').obj P).obj.obj (op V)) :
    ((smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app P).hom.app
        (op V) w =
      ((spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app
          (Eqv(X).inverse.obj P)).hom.app
        (op ((comparisonFunctor B S hS Y').obj V))
        ((smallEtaleSetRestrictionConjMate B S hS i hi P).hom.app
          (op (chartBaseChange B S hS f' V)) w) := by
  have h1 : (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app P =
      (smallEtaleDirectImage B S hS f').map
          ((smallEtaleSetRestrictionConjIso B S hS i hi).hom.app P) ≫
        (spacesSetBaseChange B S hS f' ⋙
            Res(Y')).map
          (Eqv(X').unitIso.inv.app
            ((spacesEtaleSetRestriction B S hS i hi).obj
              (Eqv(X).inverse.obj P))) ≫
        Res(Y').map
          ((spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app
            (Eqv(X).inverse.obj P)) := by
    refine (smallEtaleSetPushforwardBaseChangeIso_hom_app_split B S hS i f' f g sq hg
      hi P).trans ?_
    refine Eq.trans (congrArg (fun m ↦ _ ≫ m)
      (smallEtaleSetRestrictionConjIso_unit_cancel B S hS f g hg P)) ?_
    exact Category.comp_id _
  exact congrArg (fun m : (smallEtaleSetRestriction B S hS i hi ⋙
        smallEtaleDirectImage B S hS f').obj P ⟶
      (smallEtaleDirectImage B S hS f ⋙ smallEtaleSetRestriction B S hS g hg).obj P ↦
    m.hom.app (op V) w) h1

/-! ### The base-change compatibility of the structure maps -/

/-- The values of the mate of the homomorphism of structure sheaves of `f'` on charts. -/
private theorem counitIso_hom_app_map_conjMate (hi : IsEtale B S hS i.hom)
    (V : SmallEtale B S hS Y'.1)
    (k : StructuredArrow (op (chartBaseChange B S hS f' V)) (comparisonFunctor B S hS X').op)
    (x : (structureSetSheaf B S hS Y').obj.obj (op V)) :
    (Eqv(X).counitIso.hom.app (structureSetSheaf B S hS X)).hom.app
        (op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
        (((spacesEtaleSetRestriction B S hS i hi).obj
            (Eqv(X).inverse.obj (structureSetSheaf B S hS X))).obj.map k.hom
          ((smallEtaleSetRestrictionConjMate B S hS i hi (structureSetSheaf B S hS X)).hom.app
            (op (chartBaseChange B S hS f' V))
            ((structureSharpSet B S hS f').hom.app (op V) x))) =
      chartPullback B S hS f' V k x := by
  refine Eq.trans (congrArg (fun y ↦
    (Eqv(X).counitIso.hom.app (structureSetSheaf B S hS X)).hom.app
      (op ((smallEtalePostcomp B S hS i hi).obj k.right.unop)) y)
    (NatTrans.naturality_apply
      (smallEtaleSetRestrictionConjMate B S hS i hi (structureSetSheaf B S hS X)).hom k.hom
      ((structureSharpSet B S hS f').hom.app (op V) x)).symm) ?_
  refine Eq.trans (congrArg (fun m : Res(X').obj (Eqv(X').inverse.obj
        ((smallEtaleSetRestriction B S hS i hi).obj (structureSetSheaf B S hS X))) ⟶
      (smallEtaleSetRestriction B S hS i hi).obj (structureSetSheaf B S hS X) ↦
    m.hom.app k.right ((Eqv(X').inverse.obj ((smallEtaleSetRestriction B S hS i hi).obj
      (structureSetSheaf B S hS X))).obj.map k.hom
        ((structureSharpSet B S hS f').hom.app (op V) x)))
    (smallEtaleSetRestrictionConjMate_counit B S hS i hi (structureSetSheaf B S hS X))) ?_
  exact counitIso_hom_app_structureSharpSet B S hS f' V k x

/-- The values of the homomorphism of structure sheaves of `f` on the charts of `X'`. -/
private theorem counitIso_hom_app_map_baseChangeSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom) (V : SmallEtale B S hS Y'.1)
    (k : StructuredArrow (op (chartBaseChange B S hS f' V)) (comparisonFunctor B S hS X').op)
    (x : (structureSetSheaf B S hS Y').obj.obj (op V)) :
    (Eqv(X).counitIso.hom.app (structureSetSheaf B S hS X)).hom.app
        (op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
        (((spacesEtaleSetRestriction B S hS i hi).obj
            (Eqv(X).inverse.obj (structureSetSheaf B S hS X))).obj.map k.hom
          ((Eqv(X).inverse.obj (structureSetSheaf B S hS X)).obj.map
            ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
              ((comparisonFunctor B S hS Y').obj V)).op
            ((structureSharpSet B S hS f).hom.app
              (op ((smallEtalePostcomp B S hS g hg).obj V)) x))) =
      chartPullback B S hS f' V k x := by
  let c := (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
    ((comparisonFunctor B S hS Y').obj V)
  refine Eq.trans (congrArg (fun y ↦
    (Eqv(X).counitIso.hom.app (structureSetSheaf B S hS X)).hom.app
      (op ((smallEtalePostcomp B S hS i hi).obj k.right.unop)) y)
    (Functor.map_comp_apply (Eqv(X).inverse.obj (structureSetSheaf B S hS X)).obj c.op
      ((spacesEtalePostcomp B S hS i hi).map k.hom.unop).op
      ((structureSharpSet B S hS f).hom.app
        (op ((smallEtalePostcomp B S hS g hg).obj V)) x)).symm) ?_
  exact (counitIso_hom_app_structureSharpSet B S hS f ((smallEtalePostcomp B S hS g hg).obj V)
    (StructuredArrow.mk (Y := op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
      ((spacesEtalePostcomp B S hS i hi).map k.hom.unop ≫ c).op) x).trans
    (chartPullback_baseChangeSquare B S hS i f' f g sq hg hi V k x)

/-- The mate of the homomorphism of structure sheaves of `f'` is the restriction of that of `f`. -/
private theorem conjMate_structureSharpSet (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom) (V : SmallEtale B S hS Y'.1)
    (x : (structureSetSheaf B S hS Y').obj.obj (op V)) :
    (smallEtaleSetRestrictionConjMate B S hS i hi (structureSetSheaf B S hS X)).hom.app
        (op (chartBaseChange B S hS f' V)) ((structureSharpSet B S hS f').hom.app (op V) x) =
      (Eqv(X).inverse.obj (structureSetSheaf B S hS X)).obj.map
        ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app
          ((comparisonFunctor B S hS Y').obj V)).op
        ((structureSharpSet B S hS f).hom.app
          (op ((smallEtalePostcomp B S hS g hg).obj V)) x) :=
  spacesEtale_section_ext B S hS X' (chartBaseChange B S hS f' V)
    ((spacesEtaleSetRestriction B S hS i hi).obj
      (Eqv(X).inverse.obj (structureSetSheaf B S hS X))) fun k ↦
    counitIso_app_injective B S hS X (structureSetSheaf B S hS X)
      (op ((smallEtalePostcomp B S hS i hi).obj k.right.unop))
      ((counitIso_hom_app_map_conjMate B S hS i f' hi V k x).trans
        (counitIso_hom_app_map_baseChangeSquare B S hS i f' f g sq hg hi V k x).symm)

/-- The homomorphisms of structure sheaves are compatible with étale base change, as morphisms of
sheaves of sets. -/
theorem structureSharpSet_comp_smallEtaleSetPushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom) :
    structureSharpSet B S hS f' ≫
        (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom.app
          (structureSetSheaf B S hS X) =
      (smallEtaleSetRestriction B S hS g hg).map (structureSharpSet B S hS f) := by
  refine Sheaf.hom_ext_sections (fun V x ↦ ?_)
  let N := Eqv(X).inverse.obj (structureSetSheaf B S hS X)
  let W := (comparisonFunctor B S hS Y').obj V.unop
  let c := spacesEtaleBaseChangeSquare B S hS i f' f g sq hg
  let y := (structureSharpSet B S hS f).hom.app (op ((smallEtalePostcomp B S hS g hg).obj V.unop)) x
  refine Eq.trans (smallEtaleSetPushforwardBaseChangeIso_hom_app B S hS i f' f g sq hg hi
    (structureSetSheaf B S hS X) V.unop ((structureSharpSet B S hS f').hom.app V x)) ?_
  refine Eq.trans (spacesSetPushforwardBaseChangeIso_hom_app B S hS i f' f g sq hg N W _) ?_
  refine Eq.trans (congrArg (fun y ↦ N.obj.map (c.inv.app W).op y)
    (conjMate_structureSharpSet B S hS i f' f g sq hg hi V.unop x)) ?_
  refine Eq.trans (Functor.map_comp_apply N.obj (c.hom.app W).op (c.inv.app W).op y).symm ?_
  exact (congrArg (fun m ↦ N.obj.map m y) (congrArg Quiver.Hom.op (c.inv_hom_id_app W))).trans
    (N.obj.map_id_apply _ _)

end BaseChange

/-! ### The homomorphism of sheaves of rings -/

section Ring

variable {X X' Y Y' : AlgebraicSpaces B S hS}
    (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The inverse of `etaleStructureRingIso` is the identity on sheaves of sets. -/
theorem ringSheafMap_etaleStructureRingIso_inv (hi : IsEtale B S hS i.hom) :
    (sheafCompose (SmallEtale.topology B S hS X'.1) (forget RingCat.{u})).map
        (etaleStructureRingIso B S hS i hi).inv =
      𝟙 (structureSetSheaf B S hS X') := rfl

/-- The inverse of `etaleBaseChangeRingComparison` is the identity on sheaves of sets. -/
theorem ringSheafMap_etaleBaseChangeRingComparison_inv (hi : IsEtale B S hS i.hom) :
    (sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map
        (etaleBaseChangeRingComparison B S hS i f' hi).inv =
      𝟙 ((smallEtaleDirectImage B S hS f').obj (structureSetSheaf B S hS X')) :=
  (ringSheafMap_pullbackRingSheafMap (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f')
    (etaleStructureRingIso B S hS i hi).inv).trans
    ((congrArg (smallEtaleDirectImage B S hS f').map
        (ringSheafMap_etaleStructureRingIso_inv B S hS i hi)).trans
      ((smallEtaleDirectImage B S hS f').map_id _))

/-- The isomorphism `etaleBaseChangeRingCompIso` is the identity on sheaves of sets. -/
theorem ringSheafMap_etaleBaseChangeRingCompIso_hom (hi : IsEtale B S hS i.hom) :
    (sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map
        (etaleBaseChangeRingCompIso B S hS i f' hi).hom =
      𝟙 ((smallEtaleDirectImage B S hS f').obj (structureSetSheaf B S hS X')) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

/-- On sheaves of sets, `baseChangeStructureSharp` is the homomorphism of structure sheaves of `f'`.
-/
theorem ringSheafMap_baseChangeStructureSharp (hi : IsEtale B S hS i.hom) :
    (sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map
        (baseChangeStructureSharp B S hS i f' hi) =
      structureSharpSet B S hS f' :=
  ((sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map_comp
      (structureSharp B S hS f' ≫ (etaleBaseChangeRingComparison B S hS i f' hi).inv)
      (etaleBaseChangeRingCompIso B S hS i f' hi).hom).trans
    (((congrArg (fun m ↦ (sheafCompose (SmallEtale.topology B S hS Y'.1)
            (forget RingCat.{u})).map
          (structureSharp B S hS f' ≫ (etaleBaseChangeRingComparison B S hS i f' hi).inv) ≫ m)
        (ringSheafMap_etaleBaseChangeRingCompIso_hom B S hS i f' hi)).trans
      (Category.comp_id ((sheafCompose (SmallEtale.topology B S hS Y'.1)
        (forget RingCat.{u})).map
        (structureSharp B S hS f' ≫ (etaleBaseChangeRingComparison B S hS i f' hi).inv)))).trans
      (((sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map_comp
          (structureSharp B S hS f') (etaleBaseChangeRingComparison B S hS i f' hi).inv).trans
        ((congrArg (fun m ↦ structureSharpSet B S hS f' ≫ m)
            (ringSheafMap_etaleBaseChangeRingComparison_inv B S hS i f' hi)).trans
          (Category.comp_id (structureSharpSet B S hS f')))))

/-- The homomorphisms of structure sheaves are compatible with étale base change. -/
theorem baseChangeStructureSharp_comp_baseChangeRingMap (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    baseChangeStructureSharp B S hS i f'
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ≫
        baseChangeRingMap B S hS i f' f g sq hg =
      (smallEtaleRingRestriction B S hS g hg).map (structureSharp B S hS f) := by
  apply (sheafCompose (SmallEtale.topology B S hS Y'.1) (forget RingCat.{u})).map_injective
  refine Eq.trans ((sheafCompose (SmallEtale.topology B S hS Y'.1)
    (forget RingCat.{u})).map_comp
      (baseChangeStructureSharp B S hS i f'
        (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
      (baseChangeRingMap B S hS i f' f g sq hg)) ?_
  refine Eq.trans (congrArg (fun p ↦ p ≫ (sheafCompose (SmallEtale.topology B S hS Y'.1)
      (forget RingCat.{u})).map (baseChangeRingMap B S hS i f' f g sq hg))
    (ringSheafMap_baseChangeStructureSharp B S hS i f'
      (isEtale_of_isPullback B S hS f' i g f sq.flip hg))) ?_
  refine Eq.trans (congrArg (fun q ↦ structureSharpSet B S hS f' ≫ q)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y'.1)
      (structureRingSheaf B S hS X)
      (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom)) ?_
  exact structureSharpSet_comp_smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg
    (isEtale_of_isPullback B S hS f' i g f sq.flip hg)

/-- Étale base change for the direct image of modules. -/
@[stacks 03LX "the ordinary direct image"]
noncomputable def modulePushforwardEtaleBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    etaleModulePullback B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        modulePushforward B S hS f' ≅
      modulePushforward B S hS f ⋙ etaleModulePullback B S hS g hg :=
  modulePushforwardEtaleBaseChangeIsoOfStructureSharp B S hS i f' f g sq hg
    (baseChangeStructureSharp_comp_baseChangeRingMap B S hS i f' f g sq hg)

end Ring

end AlgebraicGeometry.Space

end
