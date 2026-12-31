/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalConormal/Retraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal

/-!
# Retractions on sections and the diagonal

Let `f : X ⟶ S` be a morphism of schemes. The diagonal is a closed immersion into an open
neighbourhood in `X ×_S X`, and both projections restricted to this neighbourhood are retractions of
it.

## Main results

* `DCAG.DiagonalConormal.appLE_retraction`: if `g ≫ r = 𝟙 X`, the maps of sections of `r` and `g`
  compose to a restriction map of `𝒪_X`.
* `DCAG.DiagonalConormal.liftCoborder_comp_fst`, `DCAG.DiagonalConormal.liftCoborder_comp_snd`: the
  two retractions.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalConormal

/-! ### Transporting `appLE` along an equality of morphisms -/

/-- Equal morphisms of schemes have equal maps `AlgebraicGeometry.Scheme.Hom.appLE` on sections. -/
theorem appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ f' ⁻¹ᵁ U) :
    Scheme.Hom.appLE f U V h = f'.appLE U V h' := by
  subst hf; rfl

/-- The maps of sections of an identity morphism are the restriction maps. -/
theorem id_appLE {X : Scheme.{u}} (U V : X.Opens) (h : V ≤ (𝟙 X) ⁻¹ᵁ U) (hVU : V ≤ U) :
    Scheme.Hom.appLE (𝟙 X) U V h = X.presheaf.map (homOfLE hVU).op :=
  (Category.id_comp _).trans rfl

/-- The restriction of sections from an open to itself is the identity. -/
theorem presheaf_map_self {X : Scheme.{u}} (U : X.Opens) (h : U ≤ U) (b : Γ(X, U)) :
    (X.presheaf.map (homOfLE h).op).hom b = b :=
  congr($(X.presheaf.map_id (.op U)) b)

/-! ### Retractions on sections -/

/-- If `g ≫ r = 𝟙 X`, the map of sections of `r` followed by that of `g` is a restriction map of
`𝒪_X`. -/
theorem appLE_retraction {X Y : Scheme.{u}} {g : X ⟶ Y} {r : Y ⟶ X} (hgr : g ≫ r = 𝟙 X)
    (U : X.Opens) (V : Y.Opens) (W : X.Opens) (h : V ≤ r ⁻¹ᵁ U) (h' : W ≤ g ⁻¹ᵁ V)
    (hWU : W ≤ U) (b : Γ(X, U)) :
    (g.appLE V W h').hom ((r.appLE U V h).hom b) =
      (X.presheaf.map (homOfLE hWU).op).hom b := by
  have hcomp : (g.appLE V W h').hom ((r.appLE U V h).hom b) =
      ((r.appLE U V h ≫ g.appLE V W h').hom) b := rfl
  refine hcomp.trans ?_
  refine (congr($(Scheme.Hom.appLE_comp_appLE g r U V W h h') b)).trans ?_
  exact congr($((appLE_congr hgr U W _ (by simpa using hWU)).trans (id_appLE U W _ hWU)) b)

/-! ### The two retractions of the diagonal -/

section Diagonal

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The first projection is a retraction of the diagonal as a closed immersion into its open
neighbourhood. -/
theorem liftCoborder_comp_fst :
    (pullback.diagonal f).liftCoborder ≫
        ((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f) = 𝟙 X :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst f f) (pullback.diagonal f).liftCoborder_ι).trans
      (pullback.diagonal_fst f))

/-- The second projection is a retraction of the diagonal as a closed immersion into its open
neighbourhood. -/
theorem liftCoborder_comp_snd :
    (pullback.diagonal f).liftCoborder ≫
        ((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f) = 𝟙 X :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd f f) (pullback.diagonal f).liftCoborder_ι).trans
      (pullback.diagonal_snd f))

end Diagonal

end DCAG.DiagonalConormal

end
