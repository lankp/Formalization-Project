/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceGeneratingSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Constructions.GradedSectionRingMap
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The morphism to projective space defined by generating sections

Let `k` be a commutative ring, `V` a `k`-module, `X` a scheme over `k`, `ℒ` an invertible
`𝒪_X`-module and `ψ : V → Γ(X, ℒ)` a `k`-linear map whose image generates `ℒ`. [Stacks, Tag 0FCY]
attaches to this datum a morphism `φ_{ℒ,ψ} : X → 𝐏(V) = Proj(Sym_k V)` together with an
isomorphism `θ : φ_{ℒ,ψ}^*𝒪_{𝐏(V)}(1) ≅ ℒ` such that `ψ` is recovered as the composite

`V → Γ(𝐏(V), 𝒪(1)) → Γ(X, φ^*𝒪(1)) → Γ(X, ℒ)`

of the universal degree-one sections, the canonical pullback of sections, and `θ`. This file
produces all three.

**On the numbering.** Tag 0FCY is an unnumbered example and has no numbered clauses; "clause (5)"
below is this library's own label for the assertions about `φ_{ℒ,ψ}`. The convention is set out in
`StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceOfModuleBundle`; the numbers do not
occur in the source.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.baseRingHom`: the ring map
  `k → Γ(X, 𝒪_X)` of the structure morphism, and `globalSectionsModule` the resulting `k`-module
  structure on the global sections of an `𝒪_X`-module.
* `DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra`: the `k`-algebra
  structure on the section ring `Γ_*(X, ℒ)`, through its degree-zero part.

## References

* [Stacks Project, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjDegreeOneRepresents
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.GradedSections (powSections sectionRing)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.SectionProduct (globalSection)

open scoped DirectSum

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

attribute [local implicit_reducible] MonoidalCategory.tensorPow

/-! ### The base ring and the `k`-module structure on sections -/

section Base

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]

/-- **The ring map `k → Γ(X, 𝒪_X)` of the structure morphism** of a scheme over `k`. -/
def baseRingHom : k →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (X ↘ Spec (CommRingCat.of k)).appTop).hom

/-- **The `k`-module structure on the global sections of an `𝒪_X`-module**, for `X` a scheme over
`k`: restriction of scalars along `baseRingHom`. -/
@[instance_reducible]
def globalSectionsModule (F : X.Modules) : Module k Γ(F, ⊤) :=
  Module.compHom _ (baseRingHom k X)

end Base

attribute [local instance] globalSectionsModule

variable (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] (L : X.Modules)
  [DCAG.Ample.IsInvertibleModule X L]

/-! ### The `k`-algebra structure on the section ring -/

/-- **The `k`-algebra structure on the section ring `Γ_*(X, ℒ)`**: scalars act through the
degree-zero part `Γ(X, 𝒪_X)` and the structure morphism. -/
@[instance_reducible]
def sectionAlgebra : Algebra k (sectionRing L) :=
  RingHom.toAlgebra ((GradedSectionRingMap.degreeZeroHom L).comp (baseRingHom k X))

end DCAG.AlgebraicGeometry.ProjectiveSpaceGeneratingSections

end
