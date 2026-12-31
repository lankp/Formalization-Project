/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NestedCocycleTail/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleReduction.Basic

/-!
# The isomorphisms between the twists on sections

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `W ⊆ U` affine opens. On sections
over an open `V`, the isomorphism of the twists on `Proj A(U)` and `Proj A(W)` is the restriction to
the image of the preimage of `V` in `Proj A(W)` followed by the isomorphism of the restriction of
`𝒪(n)` with `𝒪(n)`.

## Main results

* `pushNested_app_val`: on sections over `V`, `pushNested` is the restriction to the image of the
  preimage of `V` in `Proj A(W)` followed by `restrictTwistIso`.
* `cmpNested_app_val`: on sections over an open `V` which lies over `W`, `cmpNested` is the
  restriction to the image of the preimage of `V` in `Proj A(W)` followed by `restrictTwistIso`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.NestedCocycleReduction
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.NestedCocycleTail

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### Restriction followed by an isomorphism -/

/-- The restriction of a section of `M` to the image of `T` under the open immersion `g`, followed
by an isomorphism `e` of the restriction of `M` with `N`. -/
def chartLeg {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] {M : X.Modules}
    {N : Y.Modules} (e : (Scheme.Modules.restrictFunctor g).obj M ≅ N) {T : Y.Opens}
    {T₀ : X.Opens} (j : g ''ᵁ T ⟶ T₀) : M.val.obj (op T₀) → N.val.obj (op T) :=
  fun t ↦ e.hom.val.app (op T) (M.val.map j.op t)

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The isomorphisms of the twists -/

section Nested

variable (W U : S.Opens) (h : W ≤ U) (hW : IsAffineOpen W) (hU : IsAffineOpen U) (n : ℤ)

/-- On sections over `V`, `pushNested` is the restriction to the image of the preimage of `V` in
`Proj A(W)` followed by `restrictTwistIso`. -/
theorem pushNested_app_val (V : (relativeProj A).scheme.Opens)
    (s : (twistingSheaf (A.grading U) n).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushNested A W U h hW hU n).val.app (op V) s =
      chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU n)
        (homOfLE (image_preimage_le_preimage A W U h hW hU V)) s := by
  refine (comp_val_app_of (pushNestedUnit A W U h hW hU n) (pushNestedTail A W U h hW hU n).hom rfl
    V (pushNestedUnit_app_apply A W U h hW hU n V
      (Scheme.Hom.image_preimage_le _ _).hom s)).trans ?_
  refine (pushNestedTail_hom_val_app A W U h hW hU n V
    (eqToHom (chart_preimage_eq A W U h hW hU V)) _).trans ?_
  exact congrArg ((restrictTwistIso A W U h hW hU n).hom.val.app
    (op ((relativeProj A).chart W hW ⁻¹ᵁ V))) (map_map_eq_map _ _ _ _ s)

/-- On sections over an open `V` which lies over `W`, `cmpNested` is the restriction to the image of
the preimage of `V` in `Proj A(W)` followed by `restrictTwistIso`. -/
theorem cmpNested_app_val (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (s : (twistingSheaf (A.grading U) n).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (cmpNested A W U h hW hU n).app V hV s =
      chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU n)
        (homOfLE (image_preimage_le_preimage A W U h hW hU V)) s :=
  (cmpNested_app A W U h hW hU n V hV s).trans (pushNested_app_val A W U h hW hU n V s)

end Nested

end DCAG.AlgebraicGeometry.NestedCocycleTail

end
