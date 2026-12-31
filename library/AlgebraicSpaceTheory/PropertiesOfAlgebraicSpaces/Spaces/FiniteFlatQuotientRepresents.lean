/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# Quotient sheaves and the lift to a larger universe

## Main results

* `DCAG.Groupoids.exists_iso_sheafifyUlift_quotientPresheaf`: if a scheme represents the quotient
  sheaf of a pre-relation, the sheafification of the lifted quotient presheaf is its lifted functor
  of points.

## References

* [Stacks Project, Tag 02VG](https://stacks.math.columbia.edu/tag/02VG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace DCAG.Groupoids

/-- Let `j` be a pre-relation on a scheme $U$ over $S$ and let `f` be a morphism from $U$ to $M$. If
the quotient sheaf of `j` on an essentially small site is isomorphic to the functor of points of
$M$, compatibly with `f`, then the sheafification of the quotient presheaf with values lifted to
`Type (u + 1)` is isomorphic to the lifted functor of points of $M$, compatibly with `f`. -/
theorem exists_iso_sheafifyUlift_quotientPresheaf {S : Scheme.{u}} {C : Type (u + 1)}
    [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] [HasSheafify J (Type (u + 1))] (F : C ⥤ Over S)
    {R U M : Over S} (j : PreRelation R U) (f : U ⟶ M)
    (hM : Presheaf.IsSheaf J (points F M))
    (q : quotientSheaf (S := S) J F j ⟶ (⟨points F M, hM⟩ : Sheaf J (Type u))) (hq : IsIso q)
    (hfac : toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map f)) :
    ∃ e : sheafify J (quotientPresheaf F j ⋙ uliftFunctor.{u + 1}) ≅
        points F M ⋙ uliftFunctor.{u + 1},
      Functor.whiskerRight (toQuotientPresheaf F j) uliftFunctor.{u + 1} ≫
          toSheafify J (quotientPresheaf F j ⋙ uliftFunctor.{u + 1}) ≫ e.hom =
        Functor.whiskerRight (F.op.whiskerLeft (yoneda.map f)) uliftFunctor.{u + 1} := by
  let _ : ((equivSmallModel.{u} C).inverse.inducedTopology J).PreservesSheafification
      uliftFunctor.{u + 1, u} :=
    GrothendieckTopology.instPreservesSheafification _ _
  let _ : J.PreservesSheafification uliftFunctor.{u + 1, u} :=
    GrothendieckTopology.PreservesSheafification.transport J
      ((equivSmallModel.{u} C).inverse.inducedTopology J) (equivSmallModel.{u} C).inverse
      (Type (u + 1)) uliftFunctor.{u + 1, u}
  have hqh : IsIso q.hom := inferInstanceAs (IsIso ((sheafToPresheaf J (Type u)).map q))
  refine ⟨sheafifyComposeIso J uliftFunctor.{u + 1} (quotientPresheaf F j) ≪≫
    Functor.isoWhiskerRight (asIso q.hom) uliftFunctor.{u + 1}, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc, Category.assoc
    (Functor.whiskerRight (toQuotientPresheaf F j) uliftFunctor.{u + 1}),
    sheafComposeIso_hom_fac]
  simp only [Functor.isoWhiskerRight_hom, asIso_hom, ← Functor.whiskerRight_comp, hfac]

end DCAG.Groupoids

end

end
