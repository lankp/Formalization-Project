/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjFromSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjAwayLift
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj

/-!
# The chart morphism into a standard open of `Proj`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, let `f ∈ 𝒜 d` with `d > 0`, and let `X` be a scheme with
an open `U`. A ring map `A_{(f)} →+* Γ(X, U)`, given by a family
`DCAG.MorphismToProj.HomogeneousRatios`, determines a morphism `U ⟶ D₊(f)` ([Stacks, Tag 01N8],
first step).

## Main definitions

* `DCAG.MorphismToProj.HomogeneousRatios.toSpecAway`: The morphism `U ⟶ Spec A_{(f)}` of a family of
  homogeneous ratios: the canonical morphism `U ⟶ Spec Γ(X, U)` followed by `Spec` of the induced
  ring map.
* `DCAG.MorphismToProj.HomogeneousRatios.chart`: The chart morphism `U ⟶ D₊(f)` of a family of
  homogeneous ratios.
* `DCAG.MorphismToProj.HomogeneousRatios.chartToProj`: The chart morphism as a morphism to `Proj 𝒜`.

## Main results

* `DCAG.MorphismToProj.HomogeneousRatios.chart_ι`: The chart morphism factors the morphism into
  `Proj 𝒜` through `D₊(f)`.
* `DCAG.MorphismToProj.HomogeneousRatios.toDegreeOpen`: The chart morphism `U ⟶ D₊(f)` as a morphism
  to `U_d`.
* `DCAG.MorphismToProj.HomogeneousRatios.toSpecAway_appTop`: On global sections the morphism
  `toSpecAway` is the ring map `lift`.
* `DCAG.MorphismToProj.HomogeneousRatios.homOfLE_toSpecAway`: If `U'` is an open in `U` and the ring
  map of `R'` is that of `R` followed by restriction of sections, then the morphism of `R'` is the
  restriction of that of `R`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace DCAG.MorphismToProj.HomogeneousRatios

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {f : A} {hf : f ∈ 𝒜 d}
  {X : Scheme.{u}} {U : X.Opens} (R : HomogeneousRatios 𝒜 hf ↥Γ(X, U)) (hd : 0 < d)

/-- The morphism `U ⟶ Spec A_{(f)}` of a family of homogeneous ratios: the canonical morphism `U ⟶
Spec Γ(X, U)` followed by `Spec` of the induced ring map. -/
def toSpecAway : U.toScheme ⟶ Spec (CommRingCat.of (Away 𝒜 f)) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (R.lift hd))

/-- The chart morphism `U ⟶ D₊(f)` of a family of homogeneous ratios. -/
def chart : U.toScheme ⟶ (Proj.basicOpen 𝒜 f).toScheme :=
  R.toSpecAway hd ≫ (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv

/-- The chart morphism as a morphism to `Proj 𝒜`. -/
def chartToProj : U.toScheme ⟶ Proj 𝒜 :=
  R.toSpecAway hd ≫ Proj.awayι 𝒜 f hf hd

/-- The chart morphism factors the morphism into `Proj 𝒜` through `D₊(f)`. -/
@[reassoc] theorem chart_ι : R.chart hd ≫ (Proj.basicOpen 𝒜 f).ι = R.chartToProj hd := by
  rw [chart, chartToProj, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]

/-- On global sections the morphism `toSpecAway` is the ring map `lift`. -/
theorem toSpecAway_appTop :
    (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv ≫ (R.toSpecAway hd).appTop
      = CommRingCat.ofHom (R.lift hd) ≫ U.topIso.inv := by
  rw [toSpecAway, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]

/-! ### Alignment with the uniqueness half -/

/-- The chart morphism `U ⟶ D₊(f)` as a morphism to `U_d`. -/
def toDegreeOpen :
    U.toScheme ⟶ (AlgebraicGeometry.Proj.degreeOpen 𝒜 d).toScheme :=
  R.chart hd ≫ (AlgebraicGeometry.Proj 𝒜).homOfLE
    (DCAG.AlgebraicGeometry.MorphismsIntoProj.basicOpen_le_degreeOpen 𝒜 ⟨f, hf⟩)

/-- Reading the chart morphism into `U_d` and then into `Proj 𝒜` gives back the morphism into
`Proj 𝒜`. -/
theorem toProj_toDegreeOpen :
    DCAG.AlgebraicGeometry.MorphismsIntoProj.toProj 𝒜 (R.toDegreeOpen hd)
      = R.chartToProj hd := by
  rw [DCAG.AlgebraicGeometry.MorphismsIntoProj.toProj, toDegreeOpen, Category.assoc,
    Scheme.homOfLE_ι, R.chart_ι hd]

/-! ### Compatibility with restriction -/

/-- If `U'` is an open in `U` and the ring map of `R'` is that of `R` followed by restriction of
sections, then the morphism of `R'` is the restriction of that of `R`. -/
theorem homOfLE_toSpecAway {U' : X.Opens} (h : U' ≤ U)
    (R' : HomogeneousRatios 𝒜 hf ↥Γ(X, U'))
    (hlift : R'.lift hd
      = (CommRingCat.Hom.hom (X.presheaf.map (homOfLE h).op)).comp (R.lift hd)) :
    X.homOfLE h ≫ R.toSpecAway hd = R'.toSpecAway hd := by
  rw [toSpecAway, toSpecAway, ← Category.assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U' U h, Category.assoc, ← Spec.map_comp,
    hlift, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]

end DCAG.MorphismToProj.HomogeneousRatios
