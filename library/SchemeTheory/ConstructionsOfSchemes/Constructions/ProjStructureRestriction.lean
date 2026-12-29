/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjStructureRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjLocalizedRingMap
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of the structure sheaf between standard opens of Proj

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `f`, `g` be homogeneous elements of positive
degree with `D₊(g) ⊆ D₊(f)`. Sections of the structure sheaf of `Proj 𝒜` over a standard open
`D₊(f)` are canonically the degree-zero localization `A₍f₎`, by Mathlib's
`AlgebraicGeometry.Proj.basicOpenIsoAway`. Under those identifications the restriction map of
the structure sheaf is the canonical map `ProjectiveSpectrum.degreeZeroRingMap : A₍f₎ → A₍g₎` of
degree-zero localizations.

## Main results

* `ProjectiveSpectrum.basicOpenIsoAway_restrict`: the restriction square commutes.

## Implementation notes

Both sides of the square are compared pointwise. A section of the structure sheaf over `D₊(f)`
is a function on `D₊(f)` into the degree-zero localizations at the points, and both
identifications send a degree-zero fraction to the family of its images under
`HomogeneousLocalization.mapId`. After passing to the underlying ordinary localizations with
`HomogeneousLocalization.val`, the equality is the uniqueness part of the universal property of
`A_f`: both composites are ring maps out of `A_f` agreeing on the image of `A`.

The square of schemes is deduced from the square of rings exactly as Mathlib deduces
`AlgebraicGeometry.Proj.SpecMap_awayMap_awayι` from
`AlgebraicGeometry.Proj.awayMap_awayToSection`: transporting the ring square through
`Spec` identifies the two composites `Proj 𝒜 |_ D₊(g) ⟶ Spec A₍f₎`, and the affine charts
are the inverses of the canonical isomorphisms `Proj 𝒜 |_ D₊(f) ≅ Spec A₍f₎` composed with
the open immersions of `D₊(f)` into `Proj 𝒜`. The middle column of the source's diagram, the
`ℤ`-graded primes of `A_g`, is the space already identified with `D₊(g)` by
`AlgebraicGeometry.Proj.basicOpenIsoSpec`.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace ProjectiveSpectrum

variable {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒰 : ℕ → σ) [GradedRing 𝒰]

/-- The value of `HomogeneousLocalization.mapId` is the corresponding map of ordinary
localizations. -/
private theorem val_mapId {P Q : Submonoid S} (h : P ≤ Q)
    (a : HomogeneousLocalization 𝒰 P) :
    (HomogeneousLocalization.mapId 𝒰 h a).val =
      IsLocalization.map (M := P) (T := Q) _ (RingHom.id S) h a.val := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  change (HomogeneousLocalization.map (GradedRingHom.id 𝒰)
      (show P ≤ Q.comap (GradedRingHom.id 𝒰) from h)
      (HomogeneousLocalization.mk c)).val = _
  rw [HomogeneousLocalization.map_mk]
  simp only [HomogeneousLocalization.val_mk, GradedRingHom.id_apply]
  have hh : P ≤ Q.comap (RingHom.id S) := fun _ hx => h hx
  change Localization.mk _ _ =
    IsLocalization.map (Localization Q) (RingHom.id S) hh (Localization.mk _ _)
  rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk' (M := P)
    (S := Localization P) (T := Q) (Q := Localization Q) (hy := hh)]
  simp only [RingHom.id_apply]

/-- On standard opens of `Proj`, restriction of the structure sheaf agrees with the canonical
map of degree-zero homogeneous localizations. -/
public theorem basicOpenIsoAway_restrict (f g : S) (d e : ℕ)
    (hf : f ∈ 𝒰 d) (hd : 0 < d) (hg : g ∈ 𝒰 e) (he : 0 < e)
    (hfg : ProjectiveSpectrum.basicOpen 𝒰 g ≤ ProjectiveSpectrum.basicOpen 𝒰 f) :
    CommRingCat.ofHom
        (ProjectiveSpectrum.degreeZeroRingMap 𝒰 f g
          ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).toRingHom ≫
      (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒰 g hg he).hom =
    (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒰 f hf hd).hom ≫
      (AlgebraicGeometry.Proj 𝒰).presheaf.map (homOfLE hfg).op := by
  apply CommRingCat.hom_ext
  ext a
  apply AlgebraicGeometry.Proj.ext
  funext x
  simp only [AlgebraicGeometry.Proj.basicOpenIsoAway_hom, CommRingCat.hom_comp,
    RingHom.coe_comp, Function.comp_apply]
  apply HomogeneousLocalization.val_injective
  let y : ProjectiveSpectrum.basicOpen 𝒰 g := x
  change
    HomogeneousLocalization.val
        (((ProjectiveSpectrum.Proj.awayToSection 𝒰 g).hom
          ((ProjectiveSpectrum.degreeZeroRingMap 𝒰 f g
            ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).toRingHom a)).val y) =
      HomogeneousLocalization.val
        (((ProjectiveSpectrum.Proj.awayToSection 𝒰 f).hom a).val
          ⟨y.1, hfg y.2⟩)
  dsimp [AlgebraicGeometry.Proj.awayToSection, ProjectiveSpectrum.Proj.awayToSection]
  change
    (HomogeneousLocalization.mapId 𝒰 (Submonoid.powers_le.mpr y.2)
      ((ProjectiveSpectrum.degreeZeroRingMap 𝒰 f g
        ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg) a)).val =
    (HomogeneousLocalization.mapId 𝒰
      (Submonoid.powers_le.mpr (hfg y.2)) a).val
  rw [val_mapId, val_mapId, ProjectiveSpectrum.val_degreeZeroRingMap]
  have hmap :
      (IsLocalization.map (M := Submonoid.powers g)
        (T := y.1.asHomogeneousIdeal.toIdeal.primeCompl)
        (Localization y.1.asHomogeneousIdeal.toIdeal.primeCompl) (RingHom.id S)
        (Submonoid.powers_le.mpr y.2)).comp
          (ProjectiveSpectrum.localizedRingMap 𝒰 f g
            ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).toRingHom =
        IsLocalization.map (M := Submonoid.powers f)
          (T := y.1.asHomogeneousIdeal.toIdeal.primeCompl)
          (Localization y.1.asHomogeneousIdeal.toIdeal.primeCompl) (RingHom.id S)
          (Submonoid.powers_le.mpr (hfg y.2)) := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers f)
    ext z
    simp [RingHom.comp_apply]
  simpa [RingHom.comp_apply] using congrArg (fun φ => φ (HomogeneousLocalization.val a)) hmap

end ProjectiveSpectrum
