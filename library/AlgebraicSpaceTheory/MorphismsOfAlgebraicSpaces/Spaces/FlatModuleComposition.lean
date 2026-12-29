/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Composing relative flatness of a module, and descending it to the base

Let `X ⟶ Y ⟶ Z` be morphisms of algebraic spaces over a scheme `S`, let `F` be an `𝒪_X`-module
and let `x̄` be a geometric point of `X`, with image `ȳ` in `Y`.  Flatness of `F` at `x̄` over
`Y` is condition (2) of Stacks 05VU, flatness of the geometric stalk `F_{x̄}` over the étale
local ring `𝒪_{Y, ȳ}`, and flatness of `Y` at `ȳ` over `Z` is Stacks 03ML (2).  Stacks 05VX
has three parts:

1. if `F` is flat at `x̄` over `Y` and `Y` is flat at `ȳ` over `Z`, then `F` is flat at `x̄`
   over `Z`;
2. if `F` is flat at `x̄` over `Y`, the fibre `x̄^* F` is nonzero and `F` is flat at `x̄` over
   `Z`, then `Y` is flat at `ȳ` over `Z`;
3. if `F_{x̄}` is a faithfully flat `𝒪_{Y, ȳ}`-module and `F` is flat at `x̄` over `Z`, then
   `Y` is flat at `ȳ` over `Z`.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtGeometricPoint_comp`: part (1).

## Implementation notes

Through Stacks 05VU and Stacks 04NG all three parts are statements
about the homomorphisms of étale local rings
`𝒪_{Z, z̄} → 𝒪_{Y, ȳ} → 𝒪_{X, x̄}` of Stacks 04NG and the module `F_{x̄}` over the last of them:
part (1) is transitivity of flatness (Algebra 00HC), part (3) is flat permanence (Algebra 039V)
and part (2) reduces to part (3) because a flat module over a local ring with nonzero fibre is
faithfully flat (Algebra 00HP).  That the two homomorphisms compose to the one induced by
`X ⟶ Z` is `AlgebraicGeometry.Space.etaleLocalRingMap_comp`, and it is what makes the scalar
tower `𝒪_{Z, z̄} → 𝒪_{Y, ȳ} → F_{x̄}` hold.

The fibre `x̄^* F` of part (2) is the quotient `F_{x̄} ⧸ 𝔪_{x̄} F_{x̄}` by the maximal ideal of
`𝒪_{X, x̄}`: a geometric point of `X` is a representative of its image point with values in an
algebraically closed field, and the pullback of a quasi-coherent module along such a
representative is the fibre of its geometric stalk.  Passing from that fibre to the fibre over
`𝒪_{Y, ȳ}`, which is what Algebra 00HP asks about, uses only that the homomorphism
`𝒪_{Y, ȳ} → 𝒪_{X, x̄}` is local
(`AlgebraicGeometry.Space.isLocalHom_etaleLocalRingMap`).

No quasi-coherence hypothesis is needed: all three parts are statements about the geometric
stalk alone, and quasi-coherence enters only in identifying that stalk's fibre with a pullback
of `F`, which is not part of the formal statements.

## References

* [Stacks Project, Tag 05VX](https://stacks.math.columbia.edu/tag/05VX)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 039V](https://stacks.math.columbia.edu/tag/039V)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an `A'`-module `M` and ring maps `β : C →+* A`, `α : A →+* A'` with `γ = α ∘ β`, restrict
scalars of `M` along `α` and `γ`: flatness of `A` over `C` and of `M` over `A` give flatness of
`M` over `C`, and flatness of `M` over `C` and faithful flatness of `M` over `A` give flatness
of `A` over `C`. -/
private theorem flat_comp_and_flat_of_faithfullyFlat_compHom {C A A' : Type*} (M : Type*)
    [CommRing C] [CommRing A] [CommRing A'] [AddCommGroup M] [Module A' M] {β : C →+* A}
    {α : A →+* A'} {γ : C →+* A'} (h : γ = α.comp β) :
    letI : Algebra C A := β.toAlgebra
    letI : Module A M := Module.compHom M α
    letI : Module C M := Module.compHom M γ
    (Module.Flat C A → Module.Flat A M → Module.Flat C M) ∧
      (Module.Flat C M → Module.FaithfullyFlat A M → Module.Flat C A) := by
  let : Algebra C A := β.toAlgebra
  let : Module A M := Module.compHom M α
  let : Module C M := Module.compHom M γ
  have : IsScalarTower C A M := IsScalarTower.of_algebraMap_smul fun c n => by
    change α (β c) • n = γ c • n
    rw [h]
    rfl
  exact ⟨fun _ _ => Module.Flat.trans C A M, fun _ _ =>
    DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat M⟩

/-- If an `𝒪_X`-module `F` is flat at a geometric point `x̄` of `X` over `Y` and `Y` is flat
over `Z` at the image `ȳ` of `x̄`, then `F` is flat at `x̄` over `Z`.

Over the étale local rings this is transitivity of flatness: `F_{x̄}` is flat over `𝒪_{Y, ȳ}`
and `𝒪_{Y, ȳ}` is flat over `𝒪_{Z, z̄}`. -/
@[stacks 05VX "part (1): flatness of a module at a point composes with flatness of the base"]
theorem isFlatOverAtGeometricPoint_comp {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : Modules.{u, m} B S hS X.1 X.2)
    (xbar : GeometricPoint B S hS X.1)
    (hF : IsFlatOverAtGeometricPoint B S hS f F xbar)
    (hg : IsFlatAt B S hS g.hom (geometricPointMap f.hom xbar).image) :
    IsFlatOverAtGeometricPoint B S hS (f ≫ g) F xbar := by
  exact (flat_comp_and_flat_of_faithfullyFlat_compHom _
    (etaleLocalRingMap_comp X.2 Y.2 f.hom g.hom xbar).symm).1
    ((isFlatAt_iff_etaleLocalRingMap_flat Y.2 Z.2 g.hom (geometricPointMap f.hom xbar)).mp hg) hF

end AlgebraicGeometry.Space

end
