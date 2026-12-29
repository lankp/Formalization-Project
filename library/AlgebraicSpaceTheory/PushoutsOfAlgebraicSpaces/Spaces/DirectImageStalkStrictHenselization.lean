/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageStalkStrictHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictHenselizationClosedPointStalk
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageFlatBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.Tags.StacksAttribute

/-!
# The stalk of a direct image at a geometric point, over the strict henselization

Let `S` be a scheme, `X` an algebraic space over `S`, `f : Y ⟶ X` a quasi-compact and
quasi-separated morphism, `x̄` a geometric point of `X` and `h : Spec(𝒪_{X, x̄}) ⟶ X` the
canonical morphism.  **Stacks 0AES** asserts that for a quasi-coherent `𝒪_Y`-module `𝒢`

`(f_*𝒢)_{x̄} = Γ(Y ×_X Spec(𝒪_{X, x̄}), p^*𝒢)`,

where `p : Y ×_X Spec(𝒪_{X, x̄}) ⟶ Y` is the projection.  The source prints `p^*𝓕`; the only
module in the statement is `𝒢`, so `𝓕` is a misprint for `𝒢`, and `p^*𝒢` is what is formalized.

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationSpace` and
  `AlgebraicGeometry.Space.strictHenselizationSpaceHom`: `Spec(𝒪_{X, x̄})` as an algebraic space
  over `S` and its canonical morphism to `X`, which is
  `AlgebraicGeometry.Space.strictHenselizationToSpace` (Stacks 04KG, 04KF).

## Proof

The stalk at `x̄` of any `𝒪_X`-module `ℳ` is `Γ(Spec(𝒪_{X, x̄}), h^*ℳ)`: by Stacks 05VQ the stalk
of `h^*ℳ` at the closed point `t̄` is `𝒪_{T, t̄} ⊗_{𝒪_{X, x̄}} ℳ_{x̄}`, the homomorphism
`𝒪_{X, x̄} ⟶ 𝒪_{T, t̄}` is bijective
(`AlgebraicGeometry.Space.bijective_etaleLocalRingMap_strictHenselizationToSpace`), and over the
strictly henselian `T` the stalk at `t̄` is the module of global sections
(`AlgebraicGeometry.Space.isInitialStrictHenselizationIdNeighborhood`).  For `ℳ = f_*𝒢` the
morphism `h` is flat (`AlgebraicGeometry.Space.isFlat_strictHenselizationToSpace`), so Stacks
073K, part (1), in degree zero gives `h^*f_*𝒢 ≅ f'_*p^*𝒢` for the base change `f'` of `f`, and
global sections of a direct image are global sections upstairs.

## References

* [Stacks Project, Tag 0AES](https://stacks.math.columbia.edu/tag/0AES)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The strict henselization as an algebraic space -/

/-- **The strict henselization `Spec(𝒪_{X, x̄})` of an algebraic space at a geometric point**, as
an algebraic space over `S`: the represented presheaf of
`AlgebraicGeometry.Space.strictHenselizationObj`. -/
abbrev strictHenselizationSpace (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    AlgebraicSpaces B S hS :=
  ⟨yoneda.obj (strictHenselizationObj X.2 x), isAlgebraicSpace_yoneda B S hS _⟩

/-- **The canonical morphism `Spec(𝒪_{X, x̄}) ⟶ X`** of Stacks 04KG, as a morphism of algebraic
spaces. -/
abbrev strictHenselizationSpaceHom (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    strictHenselizationSpace X x ⟶ X :=
  ObjectProperty.homMk (strictHenselizationToSpace X.2 x)

end AlgebraicGeometry.Space

end
