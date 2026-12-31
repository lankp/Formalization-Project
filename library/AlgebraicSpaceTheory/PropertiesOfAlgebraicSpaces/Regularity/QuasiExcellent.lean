/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import SchemeTheory.MorphismsOfSchemes.QuasiExcellentEtale

/-!
# Quasi-excellent algebraic spaces

An algebraic space is quasi-excellent if it has a surjective étale morphism from a quasi-excellent
scheme.  Since quasi-excellence is local in the étale topology, every scheme étale over a
quasi-excellent algebraic space is then quasi-excellent.

## Main results

* `DCAG.AlgebraicSpace.isQuasiExcellentSpace_iff_forall_etale`: an algebraic space is
  quasi-excellent if and only if every scheme étale over it is.
* `DCAG.AlgebraicSpace.isQuasiExcellentSpace_yonedaSpace_iff`: for a scheme the notion is
  that of schemes.
* `DCAG.AlgebraicSpace.IsQuasiExcellentSpace.hasEtaleLocalProperty_isLocallyNoetherian`: a
  quasi-excellent algebraic space is locally Noetherian; `…isNoetherianSpace`: it is Noetherian if
  it is quasi-compact and quasi-separated.
* `DCAG.AlgebraicSpace.isQuasiExcellentSpace_iff_forall_isAffine`: a Noetherian algebraic
  space is quasi-excellent if and only if the ring of every affine scheme étale over it is.
* `DCAG.AlgebraicSpace.IsQuasiExcellentSpace.isQuasiExcellentScheme_and_stalk`: the schemes
  étale over a quasi-excellent algebraic space and their local rings are quasi-excellent.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 3.12, Remark 3.13.
* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 2.20,
  Lemma 2.21.
* [Stacks] The Stacks Project, Tags 03E6, 03E8 and 0HA7.

## Tags

quasi-excellent, algebraic space, étale local
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 3.13** (`rmk:quasi-excellet_is_j-2`), first claim: an algebraic space `X` is
quasi-excellent if and only if every scheme with an étale morphism to `X` is quasi-excellent
(Stacks, Tags 03E6 and 03E8).

Source statement: "[...] an algebraic space $X$ being quasi-excellent is equivalent to every
\'{e}tale morphism to $X$ from a scheme having quasi-excellent source." -/
@[paper Lan26g "rmk:quasi-excellet_is_j-2" "(étale morphisms)"]
theorem isQuasiExcellentSpace_iff_forall_etale (X : AlgebraicSpaces B S hS) :
    IsQuasiExcellentSpace X ↔ ∀ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ X.1),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) g →
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj V) :=
  exists_atlas_iff_forall_etale B S hS X.1 IsQuasiExcellentScheme X.2

/-- **Lemma 2.21** (`lem:spaces-qe`), (1): a scheme is quasi-excellent as an algebraic space if and
only if it is a quasi-excellent scheme (Stacks, Tag 0HA7).  The printed statement is for a
Noetherian scheme.

Source statement: "Suppose that $X$ is a scheme. Then $X$ is quasi-excellent in the sense of
[Definition 2.20] if, and only if, it is a quasi-excellent scheme [...]." -/
@[paper Lan26m "lem:spaces-qe-scheme"]
theorem isQuasiExcellentSpace_yonedaSpace_iff (T : BigFppfOver B S hS) :
    IsQuasiExcellentSpace (yonedaSpace B S hS T) ↔
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj T) :=
  (isQuasiExcellentSpace_iff_forall_etale _).trans ⟨fun h ↦ h T (yoneda.map (𝟙 T))
    (presheaf_yoneda_map_id_etale B S hS T), fun h V g hg ↦ by
      obtain ⟨g, rfl⟩ := yoneda.map_surjective g
      have : Etale ((BigFppfOver.toScheme B S hS).map g) :=
        (presheaf_yoneda_map_etale_iff B S hS g).1 hg
      exact (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType
        ((BigFppfOver.toScheme B S hS).map g)).1 h⟩

/-- A quasi-excellent algebraic space is locally Noetherian. -/
theorem IsQuasiExcellentSpace.hasEtaleLocalProperty_isLocallyNoetherian
    {X : AlgebraicSpaces B S hS} (h : IsQuasiExcellentSpace X) :
    HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
  h.imp fun _ h ↦ h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.isLocallyNoetherian⟩

/-- A quasi-compact quasi-separated quasi-excellent algebraic space is Noetherian. -/
theorem IsQuasiExcellentSpace.isNoetherianSpace
    {X : AlgebraicSpaces B S hS} (h : IsQuasiExcellentSpace X)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsQuasiSeparatedSpace X) :
    DCAG.AlgebraicSpace.IsNoetherianSpace X :=
  ⟨hqc, hqs, h.hasEtaleLocalProperty_isLocallyNoetherian⟩

/-- An algebraic space étale over a quasi-excellent algebraic space is quasi-excellent. -/
theorem IsQuasiExcellentSpace.of_isEtale {X Y : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) (t : Y ⟶ X) (ht : IsEtale B S hS t.hom) :
    IsQuasiExcellentSpace Y :=
  (isQuasiExcellentSpace_iff_forall_etale Y).2 fun V g hg ↦
    (isQuasiExcellentSpace_iff_forall_etale X).1 h V (g ≫ t.hom)
      (presheaf_etale_of_isEtale B S hS
        (isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS hg) ht))

/-- **Definition 2.20** (`def:qe-space`): a Noetherian algebraic space `X` is quasi-excellent if and
only if the ring `Γ(W, 𝒪_W)` is quasi-excellent for every affine scheme `W` with an étale morphism
to `X`.  The left-hand side is the definition of this library, a surjective étale morphism to `X`
from a quasi-excellent scheme; the right-hand side is the printed definition.

Source statement: "A Noetherian algebraic space $X$ is \textbf{quasi-excellent} if, for every affine
scheme $W$ with an \'{e}tale morphism $W \to X$, the ring $\Gamma(W,\mathcal{O}_W)$ is
quasi-excellent in the sense of [...]." -/
@[paper Lan26m "def:qe-space"]
theorem isQuasiExcellentSpace_iff_forall_isAffine {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) :
    IsQuasiExcellentSpace X ↔ ∀ (W : BigFppfOver B S hS)
      [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] (g : yonedaSpace B S hS W ⟶ X),
      IsEtale B S hS g.hom → IsQuasiExcellent Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) := by
  refine ⟨fun h W _ g hg ↦ ?_, fun h ↦ ?_⟩
  · have hW := (isQuasiExcellentSpace_iff_forall_etale X).1 h W g.hom
      (presheaf_etale_of_isEtale B S hS hg)
    have hT := (isQuasiExcellentScheme_tfae ((BigFppfOver.toScheme B S hS).obj W)).out 1 2
    exact hT.1 hW ⟨⊤, isAffineOpen_top _⟩
  · obtain ⟨W, g, hW, hs, hg⟩ :=
      (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX.1
    have hT := (isQuasiExcellentScheme_tfae ((BigFppfOver.toScheme B S hS).obj W)).out 1 3
    exact ⟨W, g, hs, presheaf_etale_of_isEtale B S hS hg, hT.2 ⟨PUnit,
      fun _ ↦ ⟨⊤, isAffineOpen_top _⟩, iSup_const, fun _ ↦ h W (ObjectProperty.homMk g) hg⟩⟩

/-- **Lemma 2.21** (`lem:spaces-qe`), (2): a scheme `U` with an étale morphism to a quasi-excellent
algebraic space is quasi-excellent, and its local rings are quasi-excellent Noetherian local rings.
The printed statement is for Noetherian `X` and `U`.

Source statement: "Suppose that $X$ is quasi-excellent. Then every Noetherian scheme $U$ with an
\'{e}tale morphism $U \to X$ is a quasi-excellent scheme. Moreover, every local ring of such a $U$
is a quasi-excellent Noetherian local ring." -/
@[paper Lan26m "lem:spaces-qe-etale"]
theorem IsQuasiExcellentSpace.isQuasiExcellentScheme_and_stalk {X : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) {U : BigFppfOver B S hS} (a : yonedaSpace B S hS U ⟶ X)
    (ha : IsEtale B S hS a.hom) :
    IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj U) ∧
      ∀ u : (BigFppfOver.toScheme B S hS).obj U,
        IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
          IsQuasiExcellent (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  have hU := (isQuasiExcellentSpace_iff_forall_etale X).1 h U a.hom
    (presheaf_etale_of_isEtale B S hS ha)
  have := hU.isLocallyNoetherian
  exact ⟨hU, fun u ↦ ⟨inferInstance, hU.isQuasiExcellent_stalk u⟩⟩

end DCAG.AlgebraicSpace
