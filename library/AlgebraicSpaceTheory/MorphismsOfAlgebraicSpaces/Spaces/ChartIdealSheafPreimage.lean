/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealSheafPreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian

/-!
# The ideal sheaf of a closed subspace on an étale chart

## Main results

* `AlgebraicGeometry.Space.ker_rep_snd_eq_idealSheafDataOfChart`: the ideal sheaf that a closed
  subspace induces on an étale chart is that of its base change to the chart.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- The map from the sections over an open to the global functions on it is the inverse of
`AlgebraicGeometry.Scheme.Opens.topIso`. -/
private theorem appLE_ι_top_eq_topIso_inv {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

/-- An ideal of the sections over an open does not change when it is carried to the global functions
on the open and back. -/
private theorem map_topIso_hom_map_topIso_inv {X : Scheme.{u}} (V : X.Opens)
    (I : Ideal Γ(X, V)) :
    Ideal.map (V.topIso.hom.hom) (Ideal.map (V.topIso.inv.hom) I) = I := by
  rw [Ideal.map_map,
    show (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id Γ(X, V) from
      congrArg CommRingCat.Hom.hom V.topIso.inv_hom_id,
    Ideal.map_id]

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The ideal of a closed subspace `Z` at an affine open `V` of an étale chart `A` is that of the
base change of `Z` to `A`, as an ideal of the global functions on `V`. -/
private theorem definingIdealAt_openChart (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (A : SmallEtale B S hS X.1)
    (V : ((BigFppfOver.toScheme B S hS).obj A.1.left).affineOpens) :
    definingIdealAt B S hS X Z (op (openChart B S hS X.1 A V.1)) =
      Ideal.map (V.1.topIso.inv.hom)
        ((((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd A.1.hom)).ker).ideal V) := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (openChart B S hS X.1 A V.1).1.left) := V.2
  have hTop : IsAffineOpen (⊤ : ((BigFppfOver.toScheme B S hS).obj
      (openChart B S hS X.1 A V.1).1.left).Opens) := isAffineOpen_top _
  have hcomap : ((BigFppfOver.toScheme B S hS).map
        (Z.2.2.rep.snd (openChart B S hS X.1 A V.1).1.hom)).ker =
      (((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd A.1.hom)).ker).comap V.1.ι := by
    have h := schemeKer_snd_comp B S hS Z A.1.hom (openSubHom A.1.left V.1)
    rwa [toScheme_map_openSubHom B S hS _ V.1] at h
  refine (DCAG.Divisors.ideal_ofIdealTop_top hTop _).symm.trans ?_
  refine (congrArg (fun J ↦ Scheme.IdealSheafData.ideal J ⟨⊤, hTop⟩)
    ((ker_rep_snd_eq_ofIdealTop_definingIdealAt B S hS X Z
      (openChart B S hS X.1 A V.1)).symm.trans hcomap)).trans ?_
  refine Eq.trans (DCAG.IdealSheaf.ideal_comap_appLE
    (((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd A.1.hom)).ker) V.1.ι V
    ⟨⊤, hTop⟩ V.1.ι_preimage_self.ge) ?_
  exact congrArg (fun φ ↦ Ideal.map (CommRingCat.Hom.hom φ) _) (appLE_ι_top_eq_topIso_inv V.1)

/-- For a closed subspace `Z` of `X` and an étale chart `A` of `X`, the ideal sheaf on `A` that the
ideal sheaf of `Z` induces is the kernel of the base change of $Z \to X$ to `A`. -/
theorem ker_rep_snd_eq_idealSheafDataOfChart (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (A : SmallEtale B S hS X.1) :
    ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd A.1.hom)).ker =
      idealSheafDataOfChart B S hS X (definingIdealSheaf B S hS X Z)
        (definingIdealSheaf_isCartesianOnAffineCharts B S hS X Z) A := by
  refine Scheme.IdealSheafData.ext (funext fun V ↦ ?_)
  change (((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd A.1.hom)).ker).ideal V =
    Ideal.map (openChartTopRingHom B S hS X A V.1)
      (definingIdealAt B S hS X Z (op (openChart B S hS X.1 A V.1)))
  rw [definingIdealAt_openChart]
  exact (map_topIso_hom_map_topIso_inv V.1 _).symm

end Space

end AlgebraicGeometry

end
