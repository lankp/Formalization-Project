/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelSlices.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Slices of the small étale site of an algebraic space against its equi-universe model

Let `X` be an algebraic space, `SE` its small étale ringed site (an
`AlgebraicGeometry.RingedSite.{u + 1, u, u}`) and `Y` the equi-universe model of `SE`
(`AlgebraicGeometry.Space.smallEtaleModelRingedSite`, an `AlgebraicGeometry.RingedSite.{u, u, u}`),
with the equivalence `e : Mod(𝒪_X) ≌ Mod(𝒪_Y)` of
`AlgebraicGeometry.Space.modulesEquivModelModules`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The equivalence from the category of the small étale ringed site of `F` to that of its small
model. -/
abbrev modelEqv :
    (smallEtaleRingedSite B S hS F hF).C ≌ (smallEtaleModelRingedSite B S hS F hF).C :=
  (smallEtaleModelEquivalence B S hS F).symm

/-- The functor of the reversed model equivalence is continuous for the étale topologies. -/
instance modelEqv_functor_isContinuous :
    (modelEqv B S hS F hF).functor.IsContinuous
      (smallEtaleRingedSite B S hS F hF).J (smallEtaleModelRingedSite B S hS F hF).J :=
  smallEtaleModelRingedSite_inverse_isContinuous B S hS F hF

/-- The inverse of the reversed model equivalence is continuous for the étale topologies. -/
instance modelEqv_inverse_isContinuous :
    (modelEqv B S hS F hF).inverse.IsContinuous
      (smallEtaleModelRingedSite B S hS F hF).J (smallEtaleRingedSite B S hS F hF).J :=
  smallEtaleModelRingedSite_functor_isContinuous B S hS F hF

/-- The structure map of the reversed model equivalence: the counit identifies `𝒪_X` with the direct
image of the model ring. -/
abbrev modelSharp :
    DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O ⟶
      ((modelEqv B S hS F hF).functor.sheafPushforwardContinuous RingCat.{u}
        (smallEtaleRingedSite B S hS F hF).J (smallEtaleModelRingedSite B S hS F hF).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) :=
  DCAG.SheafOfModules.reindexBackSharp (smallEtaleModelEquivalence B S hS F)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)

/-- The identity structure map of the model ring, as a map into the direct image along the model
equivalence. -/
abbrev modelSharpInv :
    DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O ⟶
      ((modelEqv B S hS F hF).inverse.sheafPushforwardContinuous RingCat.{u}
        (smallEtaleModelRingedSite B S hS F hF).J (smallEtaleRingedSite B S hS F hF).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) :=
  𝟙 _

/-- The structure map `modelSharpInv` is an isomorphism. -/
instance : IsIso (modelSharpInv B S hS F hF) := inferInstanceAs (IsIso (𝟙 _))

end AlgebraicGeometry.Space
