/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/EtaleSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Flatness over the base and étale squares

For a commutative square of schemes `j ≫ f = g ≫ e` with `j : X' ⟶ X` and `e : S' ⟶ S` étale and a
quasi-coherent module `F` on `X`, flatness of `F` over `S` at `j y` gives flatness of `j^* F` over
`S'` at `y`. For an open `U` of `S` this compares flatness of `F` over `S` at the points over `U`
with flatness over `U` of the restriction of `F`.

## Main results

* `AlgebraicGeometry.isFlatOverAt_pullback_of_etale_square`: the statement for the square.
* `AlgebraicGeometry.isFlatOverAt_of_open_restriction`,
  `AlgebraicGeometry.isFlatOver_restrict_of_flatOnPreimage`: the two implications for an open of
  `S`.

## References

* [Stacks Project, Tag 02JZ](https://stacks.math.columbia.edu/tag/02JZ)
* [Stacks Project, Tag 05B9](https://stacks.math.columbia.edu/tag/05B9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For a commutative square `j ≫ f = g ≫ e` with `j` and `e` étale and `F` quasi-coherent on `X`,
flatness of `F` over `S` at `j y` gives flatness of `j^* F` over `S'` at `y`. -/
public theorem isFlatOverAt_pullback_of_etale_square
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ S')
    (j : X' ⟶ X) (e : S' ⟶ S) [Etale j] [Etale e]
    (F : X.Modules) [F.IsQuasicoherent] (hcomm : j ≫ f = g ≫ e)
    (y : X') (hflat : IsFlatOverAt f.toLRSHom.toShHom F (j y)) :
    IsFlatOverAt g.toLRSHom.toShHom ((Scheme.Modules.pullback j).obj F) y := by
  have := DCAG.Modules.isQuasicoherent_pullback j F inferInstance
  have hcomp : IsFlatOverAt (j ≫ f).toLRSHom.toShHom
      ((Scheme.Modules.pullback j).obj F) y :=
    (isFlatOverAt_iff_modulePullback_isFlatOverAt j f F y (Flat.stalkMap j y)).mp hflat
  rw [hcomm] at hcomp
  exact (isFlatOverAt_comp_iff_of_etale g e ((Scheme.Modules.pullback j).obj F) y).mp hcomp

/-- If the pullback of a quasi-coherent module `F` to `f ⁻¹ᵁ U` is flat over `U`, then `F` is flat
over `S` at every point over `U`. -/
public theorem isFlatOverAt_of_open_restriction
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    (U : S.Opens) (x : X) (hx : f x ∈ U)
    (hflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    IsFlatOverAt f.toLRSHom.toShHom F x := by
  have := DCAG.Modules.isQuasicoherent_pullback (f ⁻¹ᵁ U).ι F inferInstance
  have h := (isFlatOverAt_comp_iff_of_etale (f ∣_ U) U.ι
    ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)
    (⟨x, hx⟩ : (f ⁻¹ᵁ U).toScheme)).mpr (hflat ⟨x, hx⟩)
  rw [morphismRestrict_ι] at h
  exact (isFlatOverAt_iff_modulePullback_isFlatOverAt (f ⁻¹ᵁ U).ι f F
    (⟨x, hx⟩ : (f ⁻¹ᵁ U).toScheme) (Flat.stalkMap (f ⁻¹ᵁ U).ι ⟨x, hx⟩)).mpr h

/-- If a quasi-coherent module `F` is flat over `S` at every point over `U`, then its pullback to `f
⁻¹ᵁ U` is flat over `U`. -/
public theorem isFlatOver_restrict_of_flatOnPreimage
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    (U : S.Opens)
    (hflat : ∀ x : X, f x ∈ U → IsFlatOverAt f.toLRSHom.toShHom F x) :
    IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F) := fun x =>
  isFlatOverAt_pullback_of_etale_square f (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι F
    (morphismRestrict_ι f U).symm x (hflat x.1 x.2)

end AlgebraicGeometry
