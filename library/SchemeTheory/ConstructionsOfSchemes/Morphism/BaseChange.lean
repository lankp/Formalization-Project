/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Composition
public import SchemeTheory.ConstructionsOfSchemes.ProjMapComposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.SectionIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Iso
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeCompAlgebra

/-!
# The data of Tag 07ZG are compatible with base change

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras and `g : S' ⟶ S` a
morphism of schemes. Write `c : Proj_{S'}(g^*A) ⟶ Proj_S(A)` and
`c' : Proj_{S'}(g^*B) ⟶ Proj_S(B)` for the base-change morphisms of Tag 01O3. Then the open of
Tag 07ZG of the pulled-back homomorphism `g^*ψ : g^*A ⟶ g^*B` is the inverse image of the open of
`ψ`, `U(g^*ψ) = c'^{-1}(U(ψ))`, and `c ∘ r_{g^*ψ} = r_ψ ∘ c'|_{U(g^*ψ)}`.

The comparison is made on the charts over the affine opens `V'` of `S'` carried by `g` into an
affine open `V` of `S`, where both base-change morphisms are `Proj` of the graded ring maps
`Γ(V, -) ⟶ Γ(V', g^*-)` of sections. The one input beyond naturality is that the sections of the
pullback of a quasi-coherent module over `V'` are generated, over the functions on `V'`, by the
pullbacks of the sections over `V` (`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`), so
that precomposing with the graded ring map of sections does not change a domain of definition.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.ofSituationHom`: the
  converse reading.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist
open scoped ChangeOfRings

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

variable {S S' : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-- A unital homomorphism of the sheaves of graded algebras of
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.situationAlgebra`, read as a homomorphism of
graded algebra data. -/
def ofSituationHom
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A) (situationAlgebra B)) :
    SheafGradedAlgebraHom A B where
  app := Φ.app
  app_mul i j U x y := Φ.map_mul i j (op U) x y
  app_one U := Φ.map_one (op U)

/-- The components of `ofSituationHom Φ` are those of `Φ`. -/
@[simp] theorem ofSituationHom_app
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A) (situationAlgebra B))
    (n : ℤ) : (ofSituationHom Φ).app n = Φ.app n := rfl

end DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

end
