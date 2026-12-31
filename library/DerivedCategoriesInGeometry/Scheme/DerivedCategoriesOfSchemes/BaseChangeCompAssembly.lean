/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeCompAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeCompLocal

/-!
# The base change composition from affine opens

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` quasi-compact and quasi-separated, `K ∈ D(𝒪_X)`, `K' ∈ D(𝒪_{X'})` and
`φ : L(g')^*K ⟶ K'`, the composition `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K ⟶ Rf'_*K'` is invertible if, for
all affine opens `V ⊆ S`, `V' ⊆ g⁻¹(V)` and `U ⊆ f⁻¹(V)`, the composition for `U` over `V' ⟶ V` is.
See also [Stacks, Tag 0DJ9].

## Main results

* `DCAG.Cohomology.BaseChangeCover.isIso_comp_of_affineOpens`: the reduction to affine opens.

## References

* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChangeCover

open _root_.AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- **The base change composition is invertible if it is over every affine open `U` of `X` that lies
over a pair of affine opens of the bases.** -/
theorem isIso_comp_of_affineOpens (sq : IsPullback g' f' f g) [QuasiCompact f]
    [QuasiSeparated f]
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X'.toSheafedSpace)))
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K')
    (hbase : ∀ (V : S.Opens) (V' : S'.Opens), IsAffineOpen V → IsAffineOpen V' →
      ∀ hle : V' ≤ g ⁻¹ᵁ V, ∀ U : X.Opens, IsAffineOpen U → U ≤ f ⁻¹ᵁ V →
        repGood% f f' g' V.ι V'.ι (g.resLE V V' hle) K K' φ U) :
    IsIso (derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom
        g.toLRSHom.toShHom (comp_toShHom_of_comm sq.w) K ≫
      (derivedPushforward f'.toLRSHom.toShHom).map φ) := by
  refine isIso_comp_of_affineCharts sq K K' φ fun V V' hV hV' hle ↦ ?_
  have : IsAffine V.toScheme := hV
  have hr : f ⁻¹ᵁ V.ι.opensRange = f ⁻¹ᵁ V := by rw [Scheme.Opens.opensRange_ι]
  have hgood := repGood_of_affineOpens (f := f) (f' := f') (g' := g') (iT := V.ι) (iT' := V'.ι)
    (gT := g.resLE V V' hle) (K := K) (K' := K') (φ := φ)
    (fun U hU hle' ↦ hbase V V' hV hV' hle U hU (hle'.trans_eq hr))
  rw [hr] at hgood
  exact hgood

end DCAG.Cohomology.BaseChangeCover
