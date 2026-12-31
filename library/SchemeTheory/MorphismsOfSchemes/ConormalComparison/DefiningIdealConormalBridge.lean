/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/DefiningIdealConormalBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Conormal.Stalk
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.SitesConormalComparison
public import SchemeTheory.MorphismsOfSchemes.ConormalSheaf.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer

/-!
# The submodule and the categorical ideal sheaf of an immersion agree

For an immersion `i : Z ⟶ X` of schemes the ideal sheaf of the canonical closed factor
`i.liftCoborder` is written in two ways here. One is the *sectionwise* kernel of
`𝒪_{i.coborderRange} ⟶ (i.liftCoborder)_* 𝒪_Z`, the ideal subsheaf
`DCAG.AlgebraicGeometry.RegularIdealSheaf.definingIdeal i`. The other is the *categorical*
kernel of the same morphism, `DCAG.Conormal.Sites.idealSheafLift i`. The two carry the same
sections, but they are different terms.

This file gives the isomorphism between them and transports it along the module pullback to an
isomorphism of the two conormal sheaves, together with its compatibility with the two inclusions
into the structure sheaf, both as an equation of morphisms and section by section, and with the
two canonical maps `ℐ ⟶ (i.liftCoborder)_* (ℐ/ℐ²)`.

## Main definitions

* `idealSheafBridge i`: the isomorphism `(definingIdeal i).toSheafOfModules ≅ idealSheafLift i`
  of sheaves of modules on `i.coborderRange`.
* `conormalSheafBridge i`: the isomorphism `RegularIdealSheaf.conormalSheaf i ≅
  DCAG.Conormal.conormalSheaf i` of sheaves of modules on `Z`.

## Implementation notes

`DCAG.AlgebraicGeometry.RegularIdealSheaf.kernelSubmodule` and
`SheafOfModules.Submodule.ker` are the same construction: the underlying family of submodules
is `LinearMap.ker` of the component of the morphism on both sides, and the remaining fields are
proofs. So `definingIdeal i` is definitionally `SheafOfModules.Submodule.ker` of the
structure-sheaf map, and `idealSheafBridge` is `SheafOfModules.Submodule.kerIsoKernel` at that
map.

## References

* [Stacks Project, Lemma 31.21.3 (Tag 063E)](https://stacks.math.columbia.edu/tag/063E)
* [Stacks Project, Definition 31.21.4 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Lemma 25.11.3 (Tag 01R3)](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Lemma 29.25.2 (Tag 01UZ)](https://stacks.math.columbia.edu/tag/01UZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.DefiningIdealBridge

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]

/-- **The two ideal sheaves of the closed factor of an immersion agree.** The sheaf of modules
attached to the ideal subsheaf `DCAG.AlgebraicGeometry.RegularIdealSheaf.definingIdeal i`,
whose sections over an open are the sections of `𝒪_{i.coborderRange}` killed by
`i.liftCoborder`, is the categorical kernel `DCAG.Conormal.Sites.idealSheafLift i` of the
same structure-sheaf map. -/
noncomputable def idealSheafBridge :
    (DCAG.AlgebraicGeometry.RegularIdealSheaf.definingIdeal i).toSheafOfModules ≅
      DCAG.Conormal.Sites.idealSheafLift i :=
  SheafOfModules.Submodule.kerIsoKernel
    (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom i.liftCoborder.toLRSHom.toShHom))

/-- **The two conormal sheaves of an immersion agree.** Both are the module pullback along
`i.liftCoborder` of an ideal sheaf of that closed factor, so this is `idealSheafBridge`
transported along that pullback. -/
noncomputable def conormalSheafBridge :
    DCAG.AlgebraicGeometry.RegularIdealSheaf.conormalSheaf i ≅
      DCAG.Conormal.conormalSheaf i :=
  (modulePullback i.liftCoborder.toLRSHom.toShHom).mapIso (idealSheafBridge i)

end DCAG.Conormal.DefiningIdealBridge

end
