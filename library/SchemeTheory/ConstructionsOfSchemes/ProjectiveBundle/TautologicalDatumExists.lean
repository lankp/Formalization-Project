/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalDatumExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Tautological
public import SchemeTheory.Divisors.ProjectiveBundle.Sections
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The universal invertible quotient on a projective bundle

Let `ℱ` be a quasi-coherent sheaf on a scheme `X` and `π : ℙ(ℱ) ⟶ X` its projective bundle. The
sheaf `𝒪(1)` is an invertible quotient of `π^*ℱ`. It is taken over along the isomorphism with the
relative `Proj` of the symmetric algebra as a `SheafGradedAlgebra`, where the twists are
constructed.

## Main definitions

* `DCAG.RelativeProj.bundlePresentationIso`: the isomorphism of the two constructions of the
  projective bundle.
* `DCAG.RelativeProj.tautologicalDatumTwist`: the sheaf `𝒪(1)`.
* `DCAG.RelativeProj.tautologicalDatumUniv`: the map `π^*ℱ ⟶ 𝒪(1)`.
* `DCAG.RelativeProj.tautologicalDatum`: the invertible quotient `𝒪(1)` of `π^*ℱ`.

## Main results

* `DCAG.RelativeProj.epi_tautologicalDatumUniv`: the map `π^*ℱ ⟶ 𝒪(1)` is an epimorphism.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]

/-- The projective bundle of `ℱ` as the relative `Proj` of the symmetric algebra, given as a
`SheafGradedAlgebra`. -/
@[ega "II 4.1.1"]
abbrev symGradedBundle : DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData
    (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)) :=
  DCAG.AlgebraicGeometry.RelativeProj.relativeProj
    (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F))

/-- The isomorphism of the two constructions of the projective bundle of `ℱ`. -/
def bundlePresentationIso : (symGradedBundle F).scheme ≅ projectiveBundle X F :=
  DCAG.ProjectiveBundle.presentationIso F (isQuasicoherentPieces_of_isQuasicoherent F)

/-- This isomorphism is one over `X`. -/
theorem bundlePresentationIso_hom_comp_toBase :
    (bundlePresentationIso F).hom ≫ projectiveBundleToBase X F = (symGradedBundle F).toBase :=
  DCAG.ProjectiveBundle.presentationIso_hom_toBase F
    (isQuasicoherentPieces_of_isQuasicoherent F)

/-- The inverse of this isomorphism is one over `X`. -/
theorem bundlePresentationIso_inv_comp_toBase :
    (bundlePresentationIso F).inv ≫ (symGradedBundle F).toBase = projectiveBundleToBase X F := by
  rw [← bundlePresentationIso_hom_comp_toBase F, Iso.inv_hom_id_assoc]

/-- The sheaf `𝒪(1)` on the projective bundle `ℙ(ℱ)`. It is reducible, so that instance search finds
that it is an inverse image. -/
abbrev tautologicalDatumTwist : (projectiveBundle X F).Modules :=
  (Scheme.Modules.pullback (bundlePresentationIso F).inv).obj
    (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
      (isQuasicoherentPieces_of_isQuasicoherent F))

/-- The sheaf `𝒪(1)` on `ℙ(ℱ)` is invertible. -/
theorem isInvertible_tautologicalDatumTwist :
    DCAG.SheafOfModules.IsInvertible (projectiveBundle X F).presheaf
      (projectiveBundle X F).ringCatSheaf.2 (tautologicalDatumTwist F) :=
  have := DCAG.ProjectiveBundleSplitting.isInvertible_tautologicalTwist F
    (isQuasicoherentPieces_of_isQuasicoherent F)
  DCAG.Modules.isInvertible_pullback (bundlePresentationIso F).inv _

/-- The map `π^*ℱ ⟶ 𝒪(1)` on `ℙ(ℱ)`. -/
def tautologicalDatumUniv :
    (Scheme.Modules.pullback (projectiveBundleToBase X F)).obj F ⟶ tautologicalDatumTwist F :=
  (Scheme.Modules.pullbackCongr (bundlePresentationIso_inv_comp_toBase F)).inv.app F ≫
    (Scheme.Modules.pullbackComp (bundlePresentationIso F).inv
      (symGradedBundle F).toBase).inv.app F ≫
    (Scheme.Modules.pullback (bundlePresentationIso F).inv).map
      (DCAG.ProjectiveBundleSplitting.tautologicalMap F
        (isQuasicoherentPieces_of_isQuasicoherent F))

/-- The map `π^*ℱ ⟶ 𝒪(1)` is an epimorphism. -/
instance epi_tautologicalDatumUniv : Epi (tautologicalDatumUniv F) := by
  have : (Scheme.Modules.pullback (bundlePresentationIso F).inv).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction (bundlePresentationIso F).inv)
  have : Epi (DCAG.ProjectiveBundleSplitting.tautologicalMap F
      (isQuasicoherentPieces_of_isQuasicoherent F)) :=
    DCAG.ProjectiveBundleSplitting.epi_tautologicalMap F _
  unfold tautologicalDatumUniv
  have h₁ := (Scheme.Modules.pullbackCongr (bundlePresentationIso_inv_comp_toBase F)).app F
    |>.isIso_inv
  have h₂ := (Scheme.Modules.pullbackComp (bundlePresentationIso F).inv
    (symGradedBundle F).toBase).app F |>.isIso_inv
  exact epi_comp' h₁.epi_of_iso (epi_comp' h₂.epi_of_iso (Functor.map_epi _ _))

/-- The sheaf `𝒪(1)` on `ℙ(ℱ)` as an invertible quotient of `π^*ℱ`. -/
def tautologicalDatum : TautologicalDatum X F where
  twist := tautologicalDatumTwist F
  invertible := isInvertible_tautologicalDatumTwist F
  univ := tautologicalDatumUniv F
  epi_univ := epi_tautologicalDatumUniv F

/-- The invertible sheaf of `tautologicalDatum F` is `𝒪(1)`. -/
@[simp]
theorem tautologicalDatum_twist : (tautologicalDatum F).twist = tautologicalDatumTwist F := rfl

/-- The epimorphism of `tautologicalDatum F` is `π^*ℱ ⟶ 𝒪(1)`. -/
@[simp]
theorem tautologicalDatum_univ : (tautologicalDatum F).univ = tautologicalDatumUniv F := rfl

end DCAG.RelativeProj

end
