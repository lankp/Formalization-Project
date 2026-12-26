/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.QuasiExcellentEtale
import FourierMukai.Statements.Notions

/-!
# Quasi-excellent algebraic spaces

An algebraic space is quasi-excellent if it has a surjective étale morphism from a quasi-excellent
scheme.  Since quasi-excellence is local in the étale topology, every scheme étale over a
quasi-excellent algebraic space is then quasi-excellent.

## Main results

* `FourierMukai.AlgebraicSpace.isQuasiExcellentSpace_iff_forall_etale`: an algebraic space is
  quasi-excellent if and only if every scheme étale over it is.
* `FourierMukai.AlgebraicSpace.isQuasiExcellentSpace_yonedaSpace_iff`: for a scheme the notion is
  that of schemes.
* `FourierMukai.AlgebraicSpace.IsQuasiExcellentSpace.hasEtaleLocalProperty_isLocallyNoetherian`: a
  quasi-excellent algebraic space is locally Noetherian; `…isNoetherianSpace`: it is Noetherian if
  it is quasi-compact and quasi-separated.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 3.12, Remark 3.13.
* [Stacks] The Stacks Project, Tags 03E6, 03E8 and 0HA7.

## Tags

quasi-excellent, algebraic space, étale local
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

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

/-- A scheme is quasi-excellent as an algebraic space if and only if it is quasi-excellent. -/
theorem isQuasiExcellentSpace_yonedaSpace_iff (T : BigFppfOver B S hS) :
    IsQuasiExcellentSpace (yonedaSpace B S hS T) ↔
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj T) :=
  exists_atlas_iff_of_representable B S hS _ IsQuasiExcellentScheme T (Iso.refl _)

/-- A quasi-excellent algebraic space is locally Noetherian. -/
theorem IsQuasiExcellentSpace.hasEtaleLocalProperty_isLocallyNoetherian
    {X : AlgebraicSpaces B S hS} (h : IsQuasiExcellentSpace X) :
    HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
  h.imp fun _ h ↦ h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.isLocallyNoetherian⟩

/-- A quasi-compact quasi-separated quasi-excellent algebraic space is Noetherian. -/
theorem IsQuasiExcellentSpace.isNoetherianSpace {hZ : B.Contains (⊤_ Scheme.{u})}
    {X : AlgebraicSpaces B S hS} (h : IsQuasiExcellentSpace X)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    FourierMukai.AlgebraicSpace.IsNoetherianSpace hZ X :=
  ⟨hqc, hqs, h.hasEtaleLocalProperty_isLocallyNoetherian⟩

/-- An algebraic space étale over a quasi-excellent algebraic space is quasi-excellent. -/
theorem IsQuasiExcellentSpace.of_isEtale {X Y : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) (t : Y ⟶ X) (ht : IsEtale B S hS t.hom) :
    IsQuasiExcellentSpace Y :=
  (isQuasiExcellentSpace_iff_forall_etale Y).2 fun V g hg ↦
    (isQuasiExcellentSpace_iff_forall_etale X).1 h V (g ≫ t.hom)
      (presheaf_etale_of_isEtale B S hS
        (isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS hg) ht))

end FourierMukai.AlgebraicSpace
