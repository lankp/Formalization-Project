/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction

/-!
# Restrictions of a section of an iterated direct image to étale charts

Let $f \colon X \to Y$ and $g \colon Y \to Z$ be morphisms of algebraic spaces and $W$ an étale
chart of $Z$. The restriction of a section of $(g \circ f)_*F = g_*f_*F$ over $W$ to an étale chart
of $X$ can be taken in two steps, by way of an étale chart of $Y$.

## Main results

* `AlgebraicGeometry.Space.directImageChartProjection_smallToposMorphismTypeU_comp`: this
  compatibility.
* `AlgebraicGeometry.Space.directImageChartProjection_comparison`: the restriction for a sheaf which
  comes from the spaces-étale site.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : AlgebraicSpaces B S hS}

/-- If $p$ has the inverse $p'$ and $r \circ p = s$, then $r = s \circ p'$. -/
private theorem eq_comp_inv_of_comp_eq {Cc : Type*} [Category Cc] {A Bb D : Cc}
    (p : A ⟶ Bb) (p' : Bb ⟶ A) (r : Bb ⟶ D) (s : A ⟶ D)
    (hp : p' ≫ p = 𝟙 Bb) (h : p ≫ r = s) : r = p' ≫ s := by
  rw [← h, ← Category.assoc, hp, Category.id_comp]

/-- If $q' \circ q = \mathrm{id}$, then $q' \circ q \circ p = p$. -/
private theorem comp_cancel_hom_inv {Cc : Type*} [Category Cc] {A Bb D : Cc} (p : A ⟶ Bb)
    (q : Bb ⟶ D) (q' : D ⟶ Bb) (hq : q ≫ q' = 𝟙 Bb) : (p ≫ q) ≫ q' = p := by
  rw [Category.assoc, hq, Category.comp_id]

/-! ### Sheaves from the spaces-étale site -/

/-- For a sheaf $H$ on the spaces-étale site, the map from the extension of $H|_{X_{\text{étale}}}$
to its right Kan extension is the composite of the isomorphism with $H$ and the unit of the
adjunction. -/
theorem smallEtaleComparisonRanIso_hom_app_restriction
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u)) :
    (smallEtaleComparisonRanIso B S hS X).hom.app
        ((smallEtaleComparisonRestriction B S hS X).obj H) =
      (smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.inv.app H ≫
        (comparisonAdjunction B S hS X).unit.app H :=
  eq_comp_inv_of_comp_eq
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.hom.app H)
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.inv.app H)
    ((smallEtaleComparisonRanIso B S hS X).hom.app
      ((smallEtaleComparisonRestriction B S hS X).obj H))
    ((comparisonAdjunction B S hS X).unit.app H)
    (Iso.inv_hom_id_app _ H) (comparisonUnitIso_hom B S hS X H)

/-- For a sheaf $H$ on the spaces-étale site of $X$, the restriction of a section of
$f_*(H|_{X_{\text{étale}}})$ over $V$ to an étale chart over $X \times_Y V$ is the restriction of
the section of $H$ over $X \times_Y V$. -/
theorem directImageChartProjection_comparison (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj
      ((smallEtaleComparisonRestriction B S hS X).obj H)) :
    (directImageChartProjection B S hS f V j).app
        ((smallEtaleComparisonRestriction B S hS X).obj H) a =
      H.obj.map j.hom
        (((smallToposMorphismTypeUComparison B S hS f).hom.app H).hom.app (op V) a) := by
  have h2 : ((smallToposMorphismTypeUComparison B S hS f).hom.app H).hom.app (op V) a =
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.inv.app H).hom.app
        (op (chartBaseChange B S hS f V)) a := rfl
  rw [h2]
  refine Eq.trans ?_ (ranProj_unit_app B S hS X (chartBaseChange B S hS f V) H j
    (((smallEtaleComparisonRestriction B S hS X).asEquivalence.unitIso.inv.app H).hom.app
      (op (chartBaseChange B S hS f V)) a))
  change (ranProj B S hS X (chartBaseChange B S hS f V) j).app
      ((smallEtaleComparisonRestriction B S hS X).obj H)
      (((smallEtaleComparisonRanIso B S hS X).hom.app
        ((smallEtaleComparisonRestriction B S hS X).obj H)).hom.app
        (op (chartBaseChange B S hS f V)) a) = _
  exact congrArg ((ranProj B S hS X (chartBaseChange B S hS f V) j).app
      ((smallEtaleComparisonRestriction B S hS X).obj H))
    (Sheaf.hom_congr_app_apply (smallEtaleComparisonRanIso_hom_app_restriction B S hS H)
      (op (chartBaseChange B S hS f V)) a)

/-- For a morphism from $F$ to the restriction of a sheaf $H$ on the spaces-étale site, the
restriction of a section of $f_*F$ has the image in $H$ given by the restriction of the section of
$H$ over $X \times_Y V$. -/
theorem directImageChartProjection_presentation (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (e : F ⟶ (smallEtaleComparisonRestriction B S hS X).obj H)
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    e.hom.app j.right ((directImageChartProjection B S hS f V j).app F a) =
      H.obj.map j.hom
        (((smallEtaleDirectImage B S hS f).map e ≫
          (smallToposMorphismTypeUComparison B S hS f).hom.app H).hom.app (op V) a) :=
  (directImageChartProjection_map B S hS f V j e a).symm.trans
    (directImageChartProjection_comparison B S hS f V j H _)

/-! ### Iterated direct images -/

/-- For étale charts $j$ over $Y \times_Z W$ and $k$ over $X \times_Y V$, the two restrictions of a
section of a sheaf $H$ on the spaces-étale site from $X \times_Z W$ to $k$ agree. -/
private theorem map_chartBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (x : H.obj.obj (op ((spacesBaseChange B S hS f).functor.obj (chartBaseChange B S hS g W)))) :
    H.obj.map (chartBaseChangeComp B S hS f g W j).op
        (H.obj.map ((spacesBaseChangeComp B S hS f g).inv.app
          ((comparisonFunctor B S hS Z).obj W)).op x) =
      H.obj.map ((spacesBaseChange B S hS f).functor.map j.hom.unop).op x := by
  refine (Functor.map_comp_apply H.obj ((spacesBaseChangeComp B S hS f g).inv.app
    ((comparisonFunctor B S hS Z).obj W)).op
    (chartBaseChangeComp B S hS f g W j).op _).symm.trans ?_
  exact congrArg (fun m : chartBaseChange B S hS f j.right.unop ⟶
      (spacesBaseChange B S hS f).functor.obj (chartBaseChange B S hS g W) ↦ H.obj.map m.op x)
    (comp_cancel_hom_inv _ _ _ (Iso.hom_inv_id_app _ _))

/-- Let $F$ be the restriction to the small étale site of a sheaf $H$ on the spaces-étale site of
$X$. The restriction of a section of $(g \circ f)_*F$ to an étale chart is the restriction for $g$
followed by that for $f$. -/
private theorem directImageChartProjection_comp_aux (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (e : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
    (α : (smallEtaleDirectImage B S hS g ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Z.1) (op W)).obj
      ((smallEtaleDirectImage B S hS f).obj F)) :
    (directImageChartProjection B S hS (f ≫ g) W
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom))).app F
        (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α) =
      (directImageChartProjection B S hS f j.right.unop k).app F
        ((directImageChartProjection B S hS g W j).app
          ((smallEtaleDirectImage B S hS f).obj F) α) := by
  refine Function.LeftInverse.injective
    (f := e.hom.hom.app k.right) (g := e.inv.hom.app k.right)
    (fun x ↦ Sheaf.iso_inv_hom_app_apply e k.right x) ?_
  have hL := directImageChartProjection_presentation B S hS (f ≫ g) W
    (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom)) F H e.hom
    (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α)
  have hR := directImageChartProjection_presentation B S hS f j.right.unop k F H e.hom
    ((directImageChartProjection B S hS g W j).app
      ((smallEtaleDirectImage B S hS f).obj F) α)
  have hM := directImageChartProjection_presentation B S hS g W j
    ((smallEtaleDirectImage B S hS f).obj F)
    (((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).obj H)
    ((smallEtaleDirectImage B S hS f).map e.hom ≫
      (smallToposMorphismTypeUComparison B S hS f).hom.app H) α
  refine hL.trans (Eq.trans ?_ (hR.trans (congrArg (H.obj.map k.hom) hM)).symm)
  refine (Functor.map_comp_apply H.obj (chartBaseChangeComp B S hS f g W j).op k.hom _).trans ?_
  refine congrArg (H.obj.map k.hom) ?_
  have hsec := Sheaf.hom_congr_app_apply
    (smallToposMorphismTypeU_comp_presentation B S hS f g F H e) (op W) α
  refine (congrArg (H.obj.map (chartBaseChangeComp B S hS f g W j).op) hsec.symm).trans ?_
  exact map_chartBaseChangeComp B S hS f g W j H _

/-- The restriction of a section of $(g \circ f)_*F$ over $W$ to an étale chart of $X$ is the
restriction for $g$ to an étale chart of $Y$, followed by the restriction for $f$. -/
theorem directImageChartProjection_smallToposMorphismTypeU_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (α : (smallEtaleDirectImage B S hS g ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Z.1) (op W)).obj
      ((smallEtaleDirectImage B S hS f).obj F)) :
    (directImageChartProjection B S hS (f ≫ g) W
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom))).app F
        (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α) =
      (directImageChartProjection B S hS f j.right.unop k).app F
        ((directImageChartProjection B S hS g W j).app
          ((smallEtaleDirectImage B S hS f).obj F) α) :=
  directImageChartProjection_comp_aux B S hS f g W j k F
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj F)
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.counitIso.app F).symm α

end AlgebraicGeometry.Space
