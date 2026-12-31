/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/GroupoidInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.GroupoidSchemes.Pullback

/-!
# The inverse of a groupoid scheme

## Main results

* `AlgebraicGeometry.groupoidInverse_involutive`: the inverse is an involution.
* `AlgebraicGeometry.groupoidHom_map_inverse`: morphisms of groupoid schemes respect inverses.

## References

* [Stacks Project, Tag 0230](https://stacks.math.columbia.edu/tag/0230)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- `r⁻¹ ∘ r` is the identity at the source of `r`. -/
private theorem compose_inverse_id_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    (w : G.inverse ≫ G.source = (𝟙 G.arrows) ≫ G.target) :
    G.compose G.inverse (𝟙 G.arrows) w = G.source ≫ G.identity := by
  change pullback.lift G.inverse (𝟙 G.arrows) w ≫ G.comp = _
  simpa only [Category.id_comp] using
    G.left_inverse G.arrows (𝟙 G.arrows) G.source_inverse

/-- `(r⁻¹)⁻¹ = r` for the arrows `r` of a groupoid scheme. -/
theorem groupoidInverse_involutive {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.inverse ≫ G.inverse = 𝟙 G.arrows := by
  let x : G.Evaluation G.arrows := G.source
  let y : G.Evaluation G.arrows := G.target
  let f : x ⟶ y := ⟨𝟙 G.arrows, Category.id_comp _, Category.id_comp _⟩
  let q : y ⟶ x := ⟨G.inverse, G.source_inverse, G.target_inverse⟩
  let q' : x ⟶ y := ⟨G.inverse ≫ G.inverse, by
    rw [Category.assoc, G.source_inverse, G.target_inverse], by
    rw [Category.assoc, G.target_inverse, G.source_inverse]⟩
  have hfq : f ≫ q = 𝟙 x := by
    apply GroupoidScheme.EvaluationHom.ext
    change G.compose ((𝟙 G.arrows) ≫ G.inverse) (𝟙 G.arrows) _ =
      G.source ≫ G.identity
    simpa only [Category.id_comp] using
      compose_inverse_id_eq G (by rw [Category.id_comp, G.source_inverse])
  have hq'q : q' ≫ q = 𝟙 x := by
    apply GroupoidScheme.EvaluationHom.ext
    change pullback.lift G.inverse (G.inverse ≫ G.inverse) _ ≫ G.comp =
      G.source ≫ G.identity
    simpa only [← Category.assoc, G.target_inverse] using
      G.right_inverse G.arrows G.inverse (by
        rw [Category.assoc, G.target_inverse, G.source_inverse])
  change q'.arrow = f.arrow
  rw [IsIso.eq_inv_of_inv_hom_id hq'q, IsIso.eq_inv_of_hom_inv_id hfq]
  simp

/-- The inverse of a groupoid scheme is an isomorphism of the scheme of arrows. -/
@[stacks 0230 "the inverse is an isomorphism"]
theorem groupoidInverse_left_isIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsIso G.inverse.left := by
  have h := congrArg Over.Hom.left (groupoidInverse_involutive G)
  exact ⟨⟨G.inverse.left, h, h⟩⟩

/-- A morphism of groupoid schemes respects inverses. -/
@[stacks 0230 "morphisms respect inverses"]
theorem groupoidHom_map_inverse {S : Scheme.{u}} {G₁ G₂ : GroupoidScheme S}
    (F : GroupoidScheme.Hom G₁ G₂) :
    F.mapArrows ≫ G₂.inverse = G₁.inverse ≫ F.mapArrows := by
  have wsrc : G₁.inverse ≫ G₁.source = (𝟙 G₁.arrows) ≫ G₁.target := by
    rw [Category.id_comp, G₁.source_inverse]
  have w' : (G₁.inverse ≫ F.mapArrows) ≫ G₂.source =
      ((𝟙 G₁.arrows) ≫ F.mapArrows) ≫ G₂.target := by
    rw [Category.id_comp, Category.assoc, F.map_source, F.map_target, ← Category.assoc,
      G₁.source_inverse]
  let x : G₂.Evaluation G₁.arrows := G₁.source ≫ F.mapObjects
  let y : G₂.Evaluation G₁.arrows := G₁.target ≫ F.mapObjects
  let u : x ⟶ y := ⟨F.mapArrows, F.map_source, F.map_target⟩
  let v : y ⟶ x := ⟨G₁.inverse ≫ F.mapArrows, by
      rw [Category.assoc, F.map_source, ← Category.assoc, G₁.source_inverse], by
      rw [Category.assoc, F.map_target, ← Category.assoc, G₁.target_inverse]⟩
  have huv : u ≫ v = 𝟙 x := by
    apply GroupoidScheme.EvaluationHom.ext
    change G₂.compose (G₁.inverse ≫ F.mapArrows) ((𝟙 G₁.arrows) ≫ F.mapArrows) w' =
      (G₁.source ≫ F.mapObjects) ≫ G₂.identity
    rw [← F.map_comp G₁.arrows G₁.inverse (𝟙 G₁.arrows) wsrc w',
      compose_inverse_id_eq G₁ wsrc, Category.assoc, ← F.map_identity, Category.assoc]
  have harrow : (CategoryTheory.inv u).arrow = F.mapArrows ≫ G₂.inverse :=
    congrArg _ (Groupoid.inv_eq_inv u).symm
  exact harrow.symm.trans
    (congrArg GroupoidScheme.EvaluationHom.arrow (IsIso.eq_inv_of_hom_inv_id huv).symm)

end AlgebraicGeometry
