/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSharpUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange

/-!
# The homomorphism of structure sheaves of an étale morphism

## Main results

* `AlgebraicGeometry.Space.restriction_map_unitIso_hom_comp_counitIso`: the triangle identity of the
  equivalence of charts and étale spaces, for a sheaf on étale spaces.
* `AlgebraicGeometry.Space.counitIso_hom_app_restrictionAdjunction_unit`: the values of the unit of
  `smallEtaleSetRestrictionAdjunction` on the charts over a base change.
* `AlgebraicGeometry.Space.toOver_map_eq_chartBaseChangeMap`: the morphism of charts in the unit is
  `chartBaseChangeMap`.
* `AlgebraicGeometry.Space.structureSharpSet_eq_unit`: the homomorphism of structure sheaves of an
  étale morphism is the unit of restriction and direct image.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : AlgebraicSpaces B S hS}

/-- The restriction of a sheaf on étale spaces over `U` to the charts of `U`. -/
local notation "Res(" U ")" => smallEtaleComparisonRestriction B S hS U

/-- The equivalence of the sheaves on étale spaces over `U` and on the charts of `U`. -/
local notation "Eqv(" U ")" =>
  Functor.asEquivalence (smallEtaleComparisonRestriction B S hS U)

/-! ### The triangle identity of the comparison equivalence -/

/-- The triangle identity of the equivalence of charts and étale spaces, for a sheaf on étale
spaces. -/
theorem restriction_map_unitIso_hom_comp_counitIso (X : AlgebraicSpaces B S hS)
    (Q : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (Q' : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (psi : Res(X).obj Q ⟶ Q') :
    Res(X).map
          (Eqv(X).unitIso.hom.app Q ≫
            Eqv(X).inverse.map psi) ≫
        Eqv(X).counitIso.hom.app Q' = psi :=
  (Eqv(X).toAdjunction.homEquiv Q
    Q').symm_apply_apply psi

/-! ### The chart projections of the unit -/

/-- The unit of `spacesEtalePostcompSheafAdjunction`, restricted to a chart. -/
private theorem map_spacesEtalePostcompSheafAdjunction_unit (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) (N : Sheaf (SpacesEtale.topology B S hS V) (Type u))
    (W : SmallEtale B S hS V.1)
    (j : StructuredArrow (op (chartBaseChange B S hS h W)) (comparisonFunctor B S hS U).op)
    (y : N.obj.obj (op ((comparisonFunctor B S hS V).obj W)))
    (nu : (smallEtalePostcomp B S hS h hh).obj j.right.unop ⟶ W)
    (hnu : (comparisonFunctor B S hS V).map nu =
      (spacesEtalePostcomp B S hS h hh).map j.hom.unop ≫
        (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
          ((comparisonFunctor B S hS V).obj W)) :
    ((spacesEtaleSetRestriction B S hS h hh).obj N).obj.map j.hom
        (((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app N).hom.app
          (op ((comparisonFunctor B S hS V).obj W)) y) =
      N.obj.map ((comparisonFunctor B S hS V).map nu).op y := by
  refine Eq.trans (congrArg (fun y ↦ N.obj.map
      ((spacesEtalePostcomp B S hS h hh).map j.hom.unop).op y)
    (spacesEtalePostcompSheafAdjunction_unit_app B S hS h hh N
      ((comparisonFunctor B S hS V).obj W) y)) ?_
  refine Eq.trans (Functor.map_comp_apply N.obj
    ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
      ((comparisonFunctor B S hS V).obj W)).op
    ((spacesEtalePostcomp B S hS h hh).map j.hom.unop).op y).symm ?_
  exact congrArg (fun m ↦ N.obj.map m y) ((congrArg Quiver.Hom.op hnu).trans op_comp).symm

/-- The values of the unit of `smallEtaleSetRestrictionAdjunction` on the charts over a base change.
-/
theorem counitIso_hom_app_restrictionAdjunction_unit (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (P : Sheaf (SmallEtale.topology B S hS V.1) (Type u)) (W : SmallEtale B S hS V.1)
    (j : StructuredArrow (op (chartBaseChange B S hS h W)) (comparisonFunctor B S hS U).op)
    (x : P.obj.obj (op W))
    (nu : (smallEtalePostcomp B S hS h hh).obj j.right.unop ⟶ W)
    (hnu : (comparisonFunctor B S hS V).map nu =
      (spacesEtalePostcomp B S hS h hh).map j.hom.unop ≫
        (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
          ((comparisonFunctor B S hS V).obj W)) :
    (Eqv(U).counitIso.hom.app
          ((smallEtaleSetRestriction B S hS h hh).obj P)).hom.app j.right
        ((Eqv(U).inverse.obj
            ((smallEtaleSetRestriction B S hS h hh).obj P)).obj.map j.hom
          (((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app P).hom.app (op W) x)) =
      P.obj.map nu.op x := by
  let N := Eqv(V).inverse.obj P
  let N' := (spacesEtaleSetRestriction B S hS h hh).obj N
  let y := (Eqv(V).counitIso.inv.app P).hom.app (op W) x
  let z := ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app N).hom.app
    (op ((comparisonFunctor B S hS V).obj W)) y
  let ψ := (smallEtaleSetRestrictionConjIso B S hS h hh).inv.app P
  let θ := Eqv(U).unitIso.hom.app N' ≫ Eqv(U).inverse.map ψ
  let ε := Eqv(U).counitIso.hom.app ((smallEtaleSetRestriction B S hS h hh).obj P)
  have hθ : Res(U).map θ ≫ ε =
      (smallEtaleSetRestriction B S hS h hh).map (Eqv(V).counitIso.hom.app P) :=
    (restriction_map_unitIso_hom_comp_counitIso B S hS U _ _ ψ).trans
      (smallEtaleSetRestrictionConjIso_inv_app B S hS h hh P)
  have hy : (Eqv(V).counitIso.hom.app P).hom.app (op W) y = x :=
    congrArg (fun m : P ⟶ P ↦ m.hom.app (op W) x) (Eqv(V).counitIso.inv_hom_id_app P)
  refine Eq.trans (congrArg (fun y ↦ ε.hom.app j.right y)
    (NatTrans.naturality_apply θ.hom j.hom z).symm) ?_
  refine Eq.trans (congrArg (fun m : Res(U).obj N' ⟶
    (smallEtaleSetRestriction B S hS h hh).obj P ↦ m.hom.app j.right (N'.obj.map j.hom z)) hθ) ?_
  refine Eq.trans (congrArg (fun y ↦ (Eqv(V).counitIso.hom.app P).hom.app
      (op ((smallEtalePostcomp B S hS h hh).obj j.right.unop)) y)
    (map_spacesEtalePostcompSheafAdjunction_unit B S hS h hh N W j y nu hnu)) ?_
  exact (NatTrans.naturality_apply (Eqv(V).counitIso.hom.app P).hom nu.op y).trans
    (congrArg (fun y ↦ P.obj.map nu.op y) hy)

/-! ### The chart morphism of the unit -/

/-- The morphism of charts in the unit is `chartBaseChangeMap`. -/
theorem toOver_map_eq_chartBaseChangeMap (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (W : SmallEtale B S hS V.1)
    (j : StructuredArrow (op (chartBaseChange B S hS h W)) (comparisonFunctor B S hS U).op)
    (nu : (smallEtalePostcomp B S hS h hh).obj j.right.unop ⟶ W)
    (hnu : (comparisonFunctor B S hS V).map nu =
      (spacesEtalePostcomp B S hS h hh).map j.hom.unop ≫
        (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
          ((comparisonFunctor B S hS V).obj W)) :
    (SmallEtale.toOver B S hS V.1).map nu = chartBaseChangeMap B S hS h W j := by
  have key : (SpacesEtale.toSpaces B S hS V).map
        ((spacesEtalePostcomp B S hS h hh).map j.hom.unop ≫
          (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
            ((comparisonFunctor B S hS V).obj W)) =
      (SpacesEtale.toSpaces B S hS U).map j.hom.unop ≫
        (spacesBaseChange B S hS h).projection.app ((comparisonFunctor B S hS V).obj W) :=
    ((SpacesEtale.toSpaces B S hS V).map_comp _ _).trans
      (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS U).map j.hom.unop ≫ m)
        (toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit B S hS h hh
          ((comparisonFunctor B S hS V).obj W)))
  apply yoneda.map_injective
  refine Eq.trans (toSpaces_comparisonFunctor_map_hom B S hS V nu).symm ?_
  refine Eq.trans (congrArg (fun m ↦ ((SpacesEtale.toSpaces B S hS V).map m).hom) hnu) ?_
  refine Eq.trans ?_ (yoneda_map_chartBaseChangeMap B S hS h W j).symm
  exact congrArg (fun m : (SpacesEtale.toSpaces B S hS U).obj
      ((comparisonFunctor B S hS U).obj j.right.unop) ⟶
      (SpacesEtale.toSpaces B S hS V).obj ((comparisonFunctor B S hS V).obj W) ↦ m.hom) key

/-! ### The structure map is the unit -/

/-- The homomorphism of structure sheaves of an étale morphism is the unit of restriction and direct
image. -/
theorem structureSharpSet_eq_unit (h : U ⟶ V) (hh : IsEtale B S hS h.hom) :
    structureSharpSet B S hS h =
      (smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
        (structureSetSheaf B S hS V) := by
  have := comparisonFunctor_full B S hS V
  refine Sheaf.hom_ext_sections (fun W x ↦ ?_)
  refine spacesEtale_section_ext B S hS U (chartBaseChange B S hS h W.unop)
    (Eqv(U).inverse.obj
      (structureSetSheaf B S hS U)) (fun j ↦ ?_)
  refine counitIso_app_injective B S hS U (structureSetSheaf B S hS U) j.right ?_
  obtain ⟨nu, hnu⟩ : ∃ nu : (smallEtalePostcomp B S hS h hh).obj j.right.unop ⟶ W.unop,
      (comparisonFunctor B S hS V).map nu =
        (spacesEtalePostcomp B S hS h hh).map j.hom.unop ≫
          (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app
            ((comparisonFunctor B S hS V).obj W.unop) :=
    ⟨(comparisonFunctor B S hS V).preimage _, (comparisonFunctor B S hS V).map_preimage _⟩
  refine Eq.trans (counitIso_hom_app_structureSharpSet B S hS h W.unop j x) ?_
  refine Eq.trans ?_ (counitIso_hom_app_restrictionAdjunction_unit B S hS h hh
    (structureSetSheaf B S hS V) W.unop j x nu hnu).symm
  exact congrArg (fun m ↦ (forget CommRingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op) x)
    (toOver_map_eq_chartBaseChangeMap B S hS h hh W.unop j nu hnu).symm

end AlgebraicGeometry.Space

end
