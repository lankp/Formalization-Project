/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/TwistCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.DegreeSection

/-!
# The cocycle condition for the direct images of the twists

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `W ⊆ W' ⊆ U` affine opens. If the
isomorphisms of the pullbacks of `𝒪(n)` between `Proj A(U)`, `Proj A(W')` and `Proj A(W)` satisfy
the cocycle condition, so do the morphisms between the direct images on the relative `Proj`.

## Main results

* `pushNested_comp_of`: if the isomorphisms of the twists satisfy the cocycle condition, so do the
  morphisms between their direct images.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.PushforwardCocycle

namespace DCAG.AlgebraicGeometry.ChartTransRelativeProj

universe u w

/-- Let `α ≫ β = γ`. If `ψβ : β^* M ⟶ N'`, `ψα : α^* N' ⟶ N` and `ψγ : γ^* M ⟶ N` satisfy the
cocycle condition, so do the morphisms between the direct images on `Z` which their adjoints define.
-/
theorem map_transpose_comp_of_cocycle {X X' Y Z : Scheme.{u}} (cY : Y ⟶ Z) (cX' : X' ⟶ Z)
    (cX : X ⟶ Z) (α : X ⟶ X') (β : X' ⟶ Y) (γ : X ⟶ Y) (hγ : α ≫ β = γ) (hβ : β ≫ cY = cX')
    (hα : α ≫ cX' = cX) (hc : γ ≫ cY = cX) {M : Y.Modules} {N' : X'.Modules} {N : X.Modules}
    (ψβ : (Scheme.Modules.pullback β).obj M ⟶ N') (ψα : (Scheme.Modules.pullback α).obj N' ⟶ N)
    (ψγ : (Scheme.Modules.pullback γ).obj M ⟶ N)
    (hcoc : (Scheme.Modules.pullbackCongr hγ).inv.app M ≫
        (Scheme.Modules.pullbackComp α β).inv.app M ≫
        (Scheme.Modules.pullback α).map ψβ ≫ ψα = ψγ) :
    ((Scheme.Modules.pushforward cY).map (transpose β M ψβ) ≫ pushforwardCompCongr β cY hβ N') ≫
        ((Scheme.Modules.pushforward cX').map (transpose α N' ψα) ≫
          pushforwardCompCongr α cX' hα N) =
      (Scheme.Modules.pushforward cY).map (transpose γ M ψγ) ≫ pushforwardCompCongr γ cY hc N := by
  refine comp_of_transpose_cocycle cY cX' cX α β γ hγ hβ hα hc M N' N _ _ _ ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ ?_)) (transpose_cocycle α β γ hγ M _ _ ψβ ψα ψγ hcoc)
  exact Scheme.Modules.hom_ext _ _ fun _ ↦ rfl

/-- The cocycle condition for the direct images, for the twists on spectra of graded rings. -/
private theorem map_transpose_comp_of_cocycle_twistingSheaf {R R' R'' : Type u} {σ σ' σ'' : Type w}
    [CommRing R] [CommRing R'] [CommRing R''] [SetLike σ R] [AddSubgroupClass σ R] [SetLike σ' R']
    [AddSubgroupClass σ' R'] [SetLike σ'' R''] [AddSubgroupClass σ'' R'']
    (𝒜 : ℕ → σ) (ℬ : ℕ → σ') (𝒞 : ℕ → σ'') [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
    {Z : Scheme.{u}} (cY : AlgebraicGeometry.Proj 𝒜 ⟶ Z) (cX' : AlgebraicGeometry.Proj ℬ ⟶ Z)
    (cX : AlgebraicGeometry.Proj 𝒞 ⟶ Z) (α : AlgebraicGeometry.Proj 𝒞 ⟶ AlgebraicGeometry.Proj ℬ)
    (β : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
    (γ : AlgebraicGeometry.Proj 𝒞 ⟶ AlgebraicGeometry.Proj 𝒜) (hγ : α ≫ β = γ) (hβ : β ≫ cY = cX')
    (hα : α ≫ cX' = cX) (hc : γ ≫ cY = cX) (n : ℤ)
    (ψβ : (Scheme.Modules.pullback β).obj (twistingSheaf 𝒜 n) ≅ twistingSheaf ℬ n)
    (ψα : (Scheme.Modules.pullback α).obj (twistingSheaf ℬ n) ≅ twistingSheaf 𝒞 n)
    (ψγ : (Scheme.Modules.pullback γ).obj (twistingSheaf 𝒜 n) ≅ twistingSheaf 𝒞 n)
    (hcoc : (Scheme.Modules.pullbackCongr hγ).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp α β).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback α).map ψβ.hom ≫ ψα.hom = ψγ.hom) :
    ((Scheme.Modules.pushforward cY).map (transpose β (twistingSheaf 𝒜 n) ψβ.hom) ≫
          pushforwardCompCongr β cY hβ (twistingSheaf ℬ n)) ≫
        ((Scheme.Modules.pushforward cX').map (transpose α (twistingSheaf ℬ n) ψα.hom) ≫
          pushforwardCompCongr α cX' hα (twistingSheaf 𝒞 n)) =
      (Scheme.Modules.pushforward cY).map (transpose γ (twistingSheaf 𝒜 n) ψγ.hom) ≫
        pushforwardCompCongr γ cY hc (twistingSheaf 𝒞 n) :=
  map_transpose_comp_of_cocycle cY cX' cX α β γ hγ hβ hα hc _ _ _ hcoc

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The cocycle condition -/

/-- If the isomorphisms of the twists satisfy the cocycle condition, so do the morphisms between
their direct images. -/
theorem pushNested_comp_of (n : ℤ) (W W' U : S.Opens)
    (hWW' : W ≤ W') (hW'U : W' ≤ U) (hWU : W ≤ U) (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (hU : IsAffineOpen U)
    (hcoc : (Scheme.Modules.pullbackCongr
            (RelativeProjTwistGlue.projInclusionMap_comp A W W' U hWW' hW'U hW hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullbackComp (projInclusionMap A W W' hWW' hW hW')
            (projInclusionMap A W' U hW'U hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullback (projInclusionMap A W W' hWW' hW hW')).map
          (ProjInclusionTwist.projInclusionTwistIso A W' U hW'U hW' hU n).hom ≫
        (ProjInclusionTwist.projInclusionTwistIso A W W' hWW' hW hW' n).hom =
      (ProjInclusionTwist.projInclusionTwistIso A W U hWU hW hU n).hom) :
    pushNested A W' U hW'U hW' hU n ≫ pushNested A W W' hWW' hW hW' n
      = pushNested A W U hWU hW hU n := by
  obtain rfl : hWU = hWW'.trans hW'U := rfl
  rw [pushNested_eq_transpose, pushNested_eq_transpose, pushNested_eq_transpose]
  exact map_transpose_comp_of_cocycle_twistingSheaf (A.grading U) (A.grading W') (A.grading W)
    ((relativeProj A).chart U hU) ((relativeProj A).chart W' hW') ((relativeProj A).chart W hW)
    (projInclusionMap A W W' hWW' hW hW') (projInclusionMap A W' U hW'U hW' hU)
    (projInclusionMap A W U (hWW'.trans hW'U) hW hU)
    (RelativeProjTwistGlue.projInclusionMap_comp A W W' U hWW' hW'U hW hW' hU)
    (projInclusionMap_comp_chart A W' U hW'U hW' hU)
    (projInclusionMap_comp_chart A W W' hWW' hW hW')
    (projInclusionMap_comp_chart A W U (hWW'.trans hW'U) hW hU) n
    (ProjInclusionTwist.projInclusionTwistIso A W' U hW'U hW' hU n)
    (ProjInclusionTwist.projInclusionTwistIso A W W' hWW' hW hW' n)
    (ProjInclusionTwist.projInclusionTwistIso A W U (hWW'.trans hW'U) hW hU n) hcoc

/-- For affine opens `W ⊆ W' ⊆ U`, the isomorphism `cmpNested` for `W ⊆ U` is the composite of those
for `W' ⊆ U` and `W ⊆ W'` if this holds for the morphisms `pushNested`. -/
theorem isComposite_cmpNested_of_pushNested_comp {S : Scheme.{u}} (A : SheafGradedAlgebra S)
    (n : ℤ) (W W' U : S.Opens) (hWW' : W ≤ W') (hW'U : W' ≤ U) (hWU : W ≤ U)
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hU : IsAffineOpen U)
    (h : pushNested A W' U hW'U hW' hU n ≫ pushNested A W W' hWW' hW hW' n
      = pushNested A W U hWU hW hU n)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV' : V ≤ (relativeProj A).toBase ⁻¹ᵁ W') :
    IsComposite (cmpNested A W' U hW'U hW' hU n) (cmpNested A W W' hWW' hW hW' n)
      (cmpNested A W U hWU hW hU n) V hV hV' := by
  intro s
  refine Eq.trans (congrArg ((cmpNested A W W' hWW' hW hW' n).app V hV)
    (cmpNested_app A W' U hW'U hW' hU n V hV' s)) ?_
  refine Eq.trans (cmpNested_app A W W' hWW' hW hW' n V hV _) ?_
  refine Eq.trans (PullbackUnit.comp_app_of (pushNested A W' U hW'U hW' hU n)
    (pushNested A W W' hWW' hW hW' n) V rfl).symm ?_
  refine Eq.trans (PullbackUnit.val_app_congr h (op V) s) ?_
  exact (cmpNested_app A W U hWU hW hU n V hV s).symm

end DCAG.AlgebraicGeometry.ChartTransRelativeProj

end
