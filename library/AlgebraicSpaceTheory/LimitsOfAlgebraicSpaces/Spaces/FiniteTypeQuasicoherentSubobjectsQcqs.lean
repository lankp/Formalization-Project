/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectsQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentExtension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectsDirected
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.Tags.StacksAttribute

/-!
# A quasi-coherent module on a qcqs algebraic space is the colimit of its finite type submodules

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S` and let `F` be a
quasi-coherent `𝒪_X`-module.  This file proves **the colimit assertion of Stacks 0829**: `F` is
the colimit of the canonical diagram of its finite type quasi-coherent submodules, with no
hypothesis beyond the source's.

## The proof

The source deduces the assertion from Stacks 07V9, which rests on absolute Noetherian
approximation, Stacks 07SU.  As the remark preceding Stacks 07V9 notes, the assertion can be
deduced from Decent Spaces, Lemma 07ST instead, and that is the route taken here: the
induction principle of Stacks 08GP, built on 07ST, propagates the étale extension property
`AlgebraicGeometry.Space.ChartExtensionProperty` — every section over an affine chart lies in a
finite type quasi-coherent submodule — from the affine algebraic spaces étale over `X` to `X`
itself (`AlgebraicGeometry.Space.chartExtensionProperty_id`).  Since directedness is already
known (`AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject`), the colimit
assertion reduces to the statement that the finite type quasi-coherent submodules of `F` have
supremum `⊤` (`AlgebraicGeometry.Space.isColimitSubobjectCocone_of_iSup_eq_top`), and the
inclusion of that supremum is locally surjective because every section over an affine chart
lies in one of them.

## Main results

* `AlgebraicGeometry.Space.ChartSubmodule.finiteTypeQuasicoherentSubobjectProperty_mk`: the
  submodule of `F` given by a chart submodule over the identity of `X` is a finite type
  quasi-coherent subobject of `F`.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/- The global instance `Abelian (SheafOfModules.{max u v r w} O)` of the cohomology of modules
leaves a stuck universe constraint against `Modules.{u, u}`; the abelian structure used here is the
one at the pinned universes. -/
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    {F : Modules.{u, u} B S hS X hX}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through the sheaf-of-modules API on the small étale ringed site of `X` is deep
/-- The submodule of `F` given by a chart submodule over the identity of `X` is a finite type
quasi-coherent subobject of `F`: it is cartesian on affine charts, hence quasi-coherent by
Stacks 03DX(2), and finitely generated over affine charts, hence of finite type. -/
theorem ChartSubmodule.finiteTypeQuasicoherentSubobjectProperty_mk
    (hF : IsCartesianOnAffineCharts F) (D : ChartSubmodule F (𝟙 X)) :
    finiteTypeQuasicoherentSubobjectProperty B S hS X hX F (Subobject.mk (D.toSubmodule F).ι) := by
  have hqc : (D.toSubmodule F).toSheafOfModules.IsQuasicoherentOnSite :=
    (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X hX _).2
      (D.isCartesianOnAffineCharts_toSubmodule hF)
  have hft : (D.toSubmodule F).toSheafOfModules.IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
      (D.isFiniteTypeOnSite_toSubmodule hF)
  let e := Subobject.underlyingIso (D.toSubmodule F).ι
  have h1 : SheafOfModules.IsQuasicoherentOnSite
      ((Subobject.mk (D.toSubmodule F).ι : Modules.{u, u} B S hS X hX)) :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm hqc
  have he : Epi e.inv := @IsIso.epi_of_iso _ _ _ _ e.inv (Iso.isIso_inv e)
  have h2 : SheafOfModules.IsFiniteType
      ((Subobject.mk (D.toSubmodule F).ι : Modules.{u, u} B S hS X hX)) :=
    DCAG.SheafOfModules.SliceFinite.isFiniteType_of_epi
      (Rs := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))
      e.inv hft
  exact ⟨h1, h2⟩

end AlgebraicGeometry.Space

end
