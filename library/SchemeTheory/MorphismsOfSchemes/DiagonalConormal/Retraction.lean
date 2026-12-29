/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalConormal/Retraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal

/-!
# The two retractions of the diagonal on sections

Let `f : X ⟶ S` be a morphism of schemes. Both projections `p₁, p₂ : X ×_S X ⟶ X` retract the
diagonal `pullback.diagonal f`, so the structure map of its canonical closed factorization sends
each of `p₁^♯ b` and `p₂^♯ b` back to `b`. Hence, for every open `V` of the coborder neighbourhood
of the diagonal and every section `b`, the difference `p₂^♯ b - p₁^♯ b` is the image of a unique
section of the ideal sheaf of the canonical closed factorization: the section `x` of the generator
clause of [Stacks, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2).

## Main results

* `DCAG.DiagonalConormal.appLE_retraction`: if `g ≫ r = 𝟙 X`, then the composite of the `appLE`
  maps of `r` and `g` is a restriction map of `𝒪_X`.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalConormal

/-! ### Transporting `appLE` along an equality of morphisms -/

/-- Equal morphisms have equal `AlgebraicGeometry.Scheme.Hom.appLE` maps. -/
theorem appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ f' ⁻¹ᵁ U) :
    Scheme.Hom.appLE f U V h = f'.appLE U V h' := by
  subst hf; rfl

/-- The `appLE` maps of an identity morphism are the restriction maps of the structure
sheaf. -/
theorem id_appLE {X : Scheme.{u}} (U V : X.Opens) (h : V ≤ (𝟙 X) ⁻¹ᵁ U) (hVU : V ≤ U) :
    Scheme.Hom.appLE (𝟙 X) U V h = X.presheaf.map (homOfLE hVU).op :=
  (Category.id_comp _).trans rfl

/-- A restriction map of the structure sheaf from an open to itself is the identity. -/
theorem presheaf_map_self {X : Scheme.{u}} (U : X.Opens) (h : U ≤ U) (b : Γ(X, U)) :
    (X.presheaf.map (homOfLE h).op).hom b = b :=
  congr($(X.presheaf.map_id (.op U)) b)

/-! ### Retractions on sections -/

/-- If `g ≫ r = 𝟙 X`, then applying `r` on sections and then `g` on sections is the restriction map
of `𝒪_X` from `U` to `W`. -/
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

/-- The first projection, read on the coborder neighbourhood of the diagonal, retracts the
canonical closed factorization of the diagonal. -/
theorem liftCoborder_comp_fst :
    (pullback.diagonal f).liftCoborder ≫
        ((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f) = 𝟙 X :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst f f) (pullback.diagonal f).liftCoborder_ι).trans
      (pullback.diagonal_fst f))

/-- The second projection, read on the coborder neighbourhood of the diagonal, retracts the
canonical closed factorization of the diagonal. -/
theorem liftCoborder_comp_snd :
    (pullback.diagonal f).liftCoborder ≫
        ((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f) = 𝟙 X :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd f f) (pullback.diagonal f).liftCoborder_ι).trans
      (pullback.diagonal_snd f))

end Diagonal

end DCAG.DiagonalConormal

end
