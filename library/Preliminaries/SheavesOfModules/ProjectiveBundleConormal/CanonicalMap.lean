/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/CanonicalMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.TensorPowers.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The canonical map of a section of a projective bundle into its conormal sheaf

Let `ℰ` be a quasi-coherent module on a scheme `X`, let `π : 𝐏(ℰ) ⟶ X` be its projective
bundle and let `u : π^*ℰ ⟶ 𝒪(1)` be the tautological map. Tag 0B3V's third clause says that a
section `σ` of `π` classifying an invertible quotient `q : ℰ ⟶ L` is a closed immersion whose
conormal sheaf receives a canonical map

  `ker(q) ⊗ L^{⊗ -1} ⟶ 𝒞_{σ(X)/𝐏(ℰ)}`.

This file constructs that map. The route is the one the clause describes, with no local
computation anywhere:

1. `u` restricted to `π^*ker(q)` is a map `v : π^*ker(q) ⟶ 𝒪(1)`; untwisting it by the
   evaluation `𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪_{𝐏(ℰ)}` gives `ṽ : (π^*ker q) ⊗ 𝒪(-1) ⟶ 𝒪_{𝐏(ℰ)}`.
2. Because `σ` classifies `q`, `σ^*v` is the transport of `ker(q) ⟶ ℰ ⟶ L`, which is zero;
   untwisting is additive and commutes with `σ^*` by Tag 01CD, so `σ^*ṽ = 0` too.
3. A map into `𝒪_{𝐏(ℰ)}` whose pullback along `σ` vanishes is killed by the unit
   `𝒪_{𝐏(ℰ)} ⟶ σ_*𝒪_X`, its transpose under `σ^* ⊣ σ_*` being `σ^*ṽ` up to the counit. So `ṽ`
   lifts through the ideal sheaf `ℐ(σ) = ker(𝒪_{𝐏(ℰ)} ⟶ σ_*𝒪_X)`.
4. Pulling that lift back along `σ` and reading the result through
   `DCAG.CartierConormal.conormalSheafIsoPullbackSelf`, which says `𝒞_σ ≅ σ^*ℐ(σ)`, gives the
   canonical map.

## Implementation notes

**Which tensor spelling.** This repository carries two monoidal structures on sheaves of
modules — the localized one, `DCAG.SheafInternalHom.monoidalCategory`, which
`DCAG.ProjBundleInverseBaseChange.negOneMulIso'` is stated over, and the re-seated one,
`SheafOfModules.monoidalCategorySheafTensor`, whose tensor product is **definitionally**
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf` (equivalently
`DCAG.SheafOfModules.Invertible.tensorProduct`, by
`DCAG.ProjectiveBundleConormal.tensorProduct_eq_tensorObj`) and whose unit is
**definitionally** `SheafOfModules.unit`. Everything below uses the second one, installed on
`AlgebraicGeometry.Scheme.Modules` as the local instance
`DCAG.ProjectiveBundleConormal.monoidalSheafTensor`. Three things decided the choice, and all
three are what make the file short:

* `DCAG.PullbackSheafTensor.sheafTensorComparison_naturality_left` is Tag 01CD's comparison in
  whiskered form for exactly this structure, which is the one step of the construction that is
  not formal;
* `SheafOfModules.monoidalPreadditiveSheafTensor` gives `(0 : A ⟶ B) ▷ T = 0` for it, which is
  the additivity step 2 needs — the localized structure has no `MonoidalPreadditive` instance.
  Step 2 is its only use, so it is introduced by `have` in that one proof rather than as a
  file-level instance; the library already carries several identical re-seatings of it;
* the unit being `SheafOfModules.unit` on the nose means the target of the untwisted map is
  literally the source of `SheafOfModules.unitToPushforwardObjUnit`, whose kernel is the ideal
  sheaf, so step 3 needs no comparison of units.

The evaluation pairing `𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪_{𝐏(ℰ)}` is therefore built here out of Tag 01CU's
successor comparison and the braiding of the tensor product sheaf rather than taken from
`DCAG.ProjBundleInverseBaseChange.negOneMulIso'`, which is the same isomorphism in the
localized spelling and would have to be crossed back twice.

**Ascription.** `DCAG.PullbackSheafTensor` states Tag 01CD over the sheaves of modules of the
underlying *ringed space*, which is definitionally `AlgebraicGeometry.Scheme.Modules` but not
syntactically; a composite mixing the two spellings is not type-correct at `implicit`
transparency, so `rw` refuses a goal containing one. `pullbackTensorComparison`,
`pullbackTensorComparisonIso` and `structureSheafUnit` are the comparison, its inverse and the
unit `𝒪_Y ⟶ f_*𝒪_X` with their types ascribed at the scheme spelling, so that the crossing
happens once per definition and every statement below stays in one category.

**Surjectivity of the tautological map is not used.** Neither `u` nor `v` is assumed
epimorphic, and nothing below would follow from it; Tag 0B3V's clause 3 asserts the existence of
the map, not that it is an isomorphism, and the latter is not proved here.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01OD](https://stacks.math.columbia.edu/tag/01OD)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open RingedSpaceModuleAdjunction
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.ProjectiveBundleSplitting
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundleConormal

/-- The monoidal structure on the sheaves of modules of a scheme whose tensor product is the
tensor product sheaf of Tag 01CA and whose unit is the structure sheaf, both definitionally.
Deliberately local: `AlgebraicGeometry.Scheme.Modules` carries more than one. -/
@[instance_reducible] local instance monoidalSheafTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  _root_.SheafOfModules.monoidalCategorySheafTensor X.toRingedSpace.sheaf

/-! ### The projective bundle, its sections and its twists -/

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

/-! ### The twisted tautological map on the kernel of an invertible quotient -/

variable (Q : DCAG.Divisors.InvertibleQuotient X E)

/-- `Q.L` is invertible in this repository's predicate, at the sheaf-condition spelling
`DCAG.ProjBundleInverseBaseChange.inverseQuotientBaseChangeIso` is stated in. -/
instance isInvertible_quotient :
    DCAG.SheafOfModules.IsInvertible X.presheaf (isSheaf_structureRingPresheaf X) Q.L :=
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr Q.invertible

end DCAG.ProjectiveBundleConormal

end
