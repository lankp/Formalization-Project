/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartCocycleRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic

/-!
# Tag 01NO's chart-level comparison on the restricted homogeneous global sections

For an inclusion `W ⊆ U` of affine opens of the base of a quasi-coherent graded algebra, Tag 01NO's
chart-level comparison `DCAG.AlgebraicGeometry.ChartTransRelativeProj.restrictTwistIso` carries
the restricted homogeneous global section of a homogeneous element of degree `k` over `U` to the
homogeneous global section of its restriction to `W`. This is the identity
`DCAG.AlgebraicGeometry.ProjInclusionDegreeSection.projInclusionTwistMap_degreeSection` for the
comparison on the pullback, carried across the factor
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, which takes the restriction of a
global section to the open image to the image of that global section under the unit of the
pullback–pushforward adjunction.

For a chain of three open immersions, the endomorphism obtained by cancelling the outer comparison
against the two inner ones fixes a global section which all three comparisons produce from one
global section upstairs.

## Main results

* `DCAG.AlgebraicGeometry.ChartCocycleRigidity.pullbackSection_eq`: the component of
  `restrictFunctorIsoPullback` carries the restriction of a global section to the open image to
  the pulled-back global section.
* `DCAG.AlgebraicGeometry.ChartCocycleRigidity.restrictTwistIso_degreeSection` and
  `isLegDegreeSection`: **Tag 01NO's chart-level comparison fixes the restricted homogeneous
  global sections**, for every inclusion of affine opens of the base and in every degree. The
  second is the first read as the per-leg predicate
  `DCAG.AlgebraicGeometry.ChartCocycleRigidity.IsLegDegreeSection`.

## Implementation notes

Every step is stated for variable schemes, morphisms and sheaves of modules, and the concrete
transition morphisms of a relative projective spectrum enter only by substitution into a generic
statement: written out at the instance, the same steps exhaust the elaborator's recursion limit
and time out in the kernel. For the same reason the three sections of `legEndo_val_app_top` are
implicit, determined by its three leg hypotheses, and `legDegree_of_pullbackSection` takes the two
factors of `restrictTwistIso` as an equation of morphisms.

`DCAG.AlgebraicGeometry.ChartCocycleRigidity.app_val_congr`, over an arbitrary sheaf of rings,
and `app_val_congr_scheme`, over a scheme with the two modules explicit, are both needed: an
equation of morphisms at one of the two readings of the structure sheaf of a projective spectrum
is read on sections only by a lemma that either leaves that sheaf of rings free or pins it.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.NestedCocycleReduction
open DCAG.AlgebraicGeometry.ProjInclusionDegreeSection
open DCAG.AlgebraicGeometry.ProjInclusionTwist
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.PullbackUnit
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.ChartCocycleRigidity

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### Crossing the `restrictFunctorIsoPullback` factor -/

universe v w uc vc

/-- **Equal morphisms of sheaves of modules act equally on a section**, over an arbitrary sheaf
of rings on an arbitrary site. -/
public theorem app_val_congr {C : Type uc} [Category.{vc} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M N : SheafOfModules.{v} R} {a b : M ⟶ N} (hab : a = b)
    (V : Cᵒᵖ) (s : (M.val.obj V : Type v)) : a.val.app V s = b.val.app V s := by
  subst hab; rfl

/-- **The unit of `f^* ⊣ f_*` at an open immersion factors through the unit of restriction**,
followed by the comparison `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
public theorem unit_eq_restrictUnit {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M =
      (Scheme.Modules.restrictAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.restrictFunctorIsoPullback f).app M).hom :=
  (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M).symm

/-- The component of `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` carries the
restriction of a global section of `M` to the image of the whole source to the image of that
global section under the unit of the pullback–pushforward adjunction. The inclusion of opens is a
free argument. -/
public theorem pullbackSection_eq {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) (s : M.val.obj (op ⊤)) (j : f ''ᵁ (⊤ : Y.Opens) ⟶ ⊤) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M).hom.val.app (op ⊤)
        (M.val.map j.op s) = pullbackSection f M s := by
  refine Eq.symm (Eq.trans (comp_val_app_of _ _ (unit_eq_restrictUnit f M) ⊤
    (restrictAdjunction_unit_val_app f M ⊤ s)) ?_)
  refine Eq.trans (pushforward_map_val_app f _ ⊤ _) ?_
  exact congrArg
    (((Scheme.Modules.restrictFunctorIsoPullback f).app M).hom.val.app (op ⊤))
    (map_val_congr M _ j s)

/-- **An isomorphism of sheaves of modules presented as the restriction-to-pullback comparison
followed by a morphism out of the pullback carries a restricted global section to the image of the
pulled-back one.** The two factors are supplied as an equation of morphisms `hφ`. -/
public theorem legDegree_of_pullbackSection {X Y : Scheme.{u}} (p : Y ⟶ X) [IsOpenImmersion p]
    {M : X.Modules} {N : Y.Modules} {φ : (Scheme.Modules.restrictFunctor p).obj M ⟶ N}
    (ψ : (Scheme.Modules.pullback p).obj M ⟶ N)
    (hφ : φ = ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom ≫ ψ)
    (s : M.val.obj (op ⊤)) {t : N.val.obj (op ⊤)} (j : p ''ᵁ (⊤ : Y.Opens) ⟶ ⊤)
    (ht : ψ.val.app (op ⊤) (pullbackSection p M s) = t) :
    φ.val.app (op ⊤) (M.val.map j.op s) = t :=
  (comp_val_app_of _ ψ hφ ⊤ (pullbackSection_eq p M s j)).trans ht

/-! ### The instance: Tag 01NO's chart-level comparison -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- **Tag 01NO's chart-level comparison carries the restricted homogeneous global section of a
homogeneous element to the homogeneous global section of its restriction**, for every inclusion
`W ⊆ U` of affine opens of the base and in every degree. The inclusion of opens is a free
argument, and the twist on the larger chart is read as a sheaf of modules on that chart. -/
public theorem restrictTwistIso_degreeSection (k : ℕ) (c : (A.grading U) k)
    (j : projInclusionMap A W U h hW hU ''ᵁ
      (⊤ : (AlgebraicGeometry.Proj (A.grading W)).Opens) ⟶ ⊤) :
    (restrictTwistIso A W U h hW hU (k : ℤ)).hom.val.app (op ⊤)
        ((twistingSheaf (A.grading U) (k : ℤ) :
            (AlgebraicGeometry.Proj (A.grading U)).Modules).val.map j.op
          (degreeSection (A.grading U) k c)) =
      degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩ :=
  legDegree_of_pullbackSection (projInclusionMap A W U h hW hU)
    (projInclusionTwistIso A W U h hW hU (k : ℤ)).hom rfl
    (degreeSection (A.grading U) k c) j
    ((app_val_congr (projInclusionTwistIso_hom A W U h hW hU (k : ℤ)) (op ⊤)
        (pullbackSection (projInclusionMap A W U h hW hU)
          (twistingSheaf (A.grading U) (k : ℤ)) (degreeSection (A.grading U) k c))).trans
      (projInclusionTwistMap_degreeSection A W U h hW hU k c))

end DCAG.AlgebraicGeometry.ChartCocycleRigidity

end
