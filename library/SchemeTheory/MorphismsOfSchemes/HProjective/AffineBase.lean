/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/AffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Ampleness on the open subscheme `⊤`

An invertible module on a scheme `X` is ample if its restriction to the open subscheme `⊤` of `X` is
ample.

## Main definitions

* `DCAG.HProjective.topPullbackIso`: the inverse image of `L|_⊤` under `X ≅ ⊤` is `L`.

## Main results

* `DCAG.HProjective.isAmple_of_isAmple_restrictTop`: if `L|_⊤` is ample, then `L` is ample.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.HProjective

/-- The inverse image of the restriction `L|_⊤` under the isomorphism `X ≅ ⊤` is `L`. -/
def topPullbackIso (X : Scheme.{u}) (L : X.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule X.topIso.inv
      (DCAG.AmpleLocallyClosed.pullbackModule (⊤ : X.Opens).ι L) ≅ L := by
  refine (Scheme.Modules.pullbackComp X.topIso.inv (⊤ : X.Opens).ι).app L ≪≫ ?_
  refine eqToIso ?_ ≪≫ (Scheme.Modules.pullbackId X).app L
  rw [show X.topIso.inv ≫ (⊤ : X.Opens).ι = 𝟙 X from X.topIso.inv_hom_id]

/-- An invertible module `L` on `X` is ample if its restriction to the open subscheme `⊤` is ample.
-/
theorem isAmple_of_isAmple_restrictTop {X : Scheme.{u}} (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L]
    (h : DCAG.Ample.IsAmple (⊤ : X.Opens).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (⊤ : X.Opens).ι L)) :
    DCAG.Ample.IsAmple X L :=
  (DCAG.RelativeVeryAmple.isAmple_congr _ _ (topPullbackIso X L)).mp
    (DCAG.SectionExtension.isAmple_pullbackModule X.topIso.inv _ h
      (Or.inl ⟨inferInstance, inferInstance⟩))

end DCAG.HProjective
