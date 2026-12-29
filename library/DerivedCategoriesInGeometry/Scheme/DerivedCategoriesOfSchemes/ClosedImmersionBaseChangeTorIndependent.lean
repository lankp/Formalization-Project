/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/ClosedImmersionBaseChangeTorIndependent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapUnderived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingPushforwardColimits
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# Tor-independent base change along a closed immersion

Consider a cartesian diagram of schemes

```
Z' --i'--> X'
|g          |f
Z --i-----> X
```

where `i` is a closed immersion.  If `Z` and `X'` are Tor independent over `X`, then
`Ri'_* ∘ Lg^* = Lf^* ∘ Ri_*` as functors `D(𝒪_Z) ⟶ D(𝒪_{X'})`: the canonical derived base change
map `Lf^*(Ri_* K) ⟶ Ri'_*(Lg^* K)` of Stacks 08HY is an isomorphism for every `K`.

The proof follows the source.  Invertibility is tested on derived stalks; away from `Z'` both
sides vanish.  At a point `i' w`, write `K` as the class of a K-flat complex `P`.  Since `i_*` and
`i'_*` are exact, and `Lg^*` is computed on `P` by `g^*`, the base change map at `P` is the
comparison `Lf^*(i_* P) ⟶ f^*(i_* P)` followed by the underived base change map
`f^*(i_* P) ⟶ i'_*(g^* P)` (`derivedBaseChangeMap_Qh_comparison`).  On stalks at `i' w` the first
is the comparison `(i_*P)_{x} ⊗ᴸ 𝒪_{X',i'w} ⟶ (i_*P)_{x} ⊗ 𝒪_{X',i'w}`, which is invertible by
Tor independence, `(i_*P)_x` being the restriction of the K-flat complex `P_{gw}`; the second is
invertible because `𝒪_{Z',w} = 𝒪_{Z,gw} ⊗ 𝒪_{X',i'w}`.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.Cohomology.DerivedBaseChange

noncomputable section

namespace DCAG.Cohomology.ClosedImmersionBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The mate on components -/

section Mate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- The component of a mate: the unit of the second adjunction, then the right adjoint of the
two-square, then the right adjoint of the image of the counit of the first adjunction. -/
theorem mateEquiv_app_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) (d : D) :
    (mateEquiv adj₁ adj₂ α).app d =
      adj₂.unit.app (G.obj (R₁.obj d)) ≫ R₂.map (α.app (R₁.obj d)) ≫
        R₂.map (H.map (adj₁.counit.app d)) := by
  simp [mateEquiv]

end Mate

end DCAG.Cohomology.ClosedImmersionBaseChange

end

end
