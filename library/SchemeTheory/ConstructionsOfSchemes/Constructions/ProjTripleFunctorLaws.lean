/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTriplePullback
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The two functor laws for the pullback of a triple

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring. A *triple* over a scheme `Y`, in the sense of Section
27.12, is an integer `d ≥ 1`, an invertible `𝒪_Y`-module `L` and a graded ring map
`ψ : A^{(d)} ⟶ Γ_*(Y, L)` whose degree-`d` values generate `L`, and
`DCAG.AlgebraicGeometry.ProjTriplePullback.pullbackTriple` pulls a triple back along a morphism
of schemes. The pullback of a triple along an identity is strictly equivalent
(`DCAG.AlgebraicGeometry.ProjTripleClassifying.SectionsEquiv`) to the triple, and the pullback
along a composite is strictly equivalent to the twice-pulled-back triple.

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.sectionsEquiv_pullbackTriple_id`: the identity
  functor law of Section 27.12.
* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackCompIso_hom_app_tensorUnit` and
  `pullbackCompIso_comp_pullbackNatTensorPowIso_inv`: the composition law for the comparison of
  the tensor powers, in degree zero and in every degree.
* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackSectionHom_comp`: pulling a global
  section back along a composite is pulling it back twice, read through the composition law.
* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.congr_hom_app_pullSection_comp` and
  `sectionsEquiv_pullbackSections_comp`: the same on sections, and for the graded map of a
  triple.
* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackNatTensorPowIso_inv_one_comp_unitorPow`
  and `unitorPow_hom_app_pullSection_one`: in degree one the comparison of [Stacks, Tag 01CD] is
  compatible with the two left unitors, as an identity of morphisms and on sections.

## Implementation notes

`DCAG.PullbackUnitSection.unitPullbackHom` is by definition
`DCAG.PullbackTensorCoherence.pullbackUnitComparison` conjugated by the comparison of the two
unit objects, but a goal in which a tactic has performed that unfolding is not type-correct at the
transparency the rewriting tactics check their motives at, and every later `rw` and `simp` then
fails with a missing pattern. So `pullbackUnitComparison_comp_conj` is stated in the unfolded
spelling and the folded form is obtained from it by `:=`.

## References

* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01NC](https://stacks.math.columbia.edu/tag/01NC)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.Ample (IsInvertibleModule)
open DCAG.AmplePullbackPart1 (natTensorPowCongr)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator
  pullbackNatTensorPowIso_inv_succ)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  top_le_preimage_top)
open DCAG.AlgebraicGeometry.ProjChartSectionPullback (pullbackNatTensorPowIso_inv_zero)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTripleFunctorLaws

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] tensorPow

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

variable {Y : Scheme.{u}}

/-! ### The identity law on the pullback of a section -/

/-- Equal morphisms out of a pullback agree on the pullback of a global section. -/
private theorem app_pullbackSectionHom_congr {X Z : Scheme.{u}} (j : X ⟶ Z) {M : Z.Modules}
    {N : X.Modules} {φ φ' : (Scheme.Modules.pullback j).obj M ⟶ N} (h : φ = φ') (x : Γ(M, ⊤)) :
    φ.app ⊤ (pullbackSectionHom j M ⊤ ⊤ (top_le_preimage_top j) x)
      = φ'.app ⊤ (pullbackSectionHom j M ⊤ ⊤ (top_le_preimage_top j) x) := by
  rw [h]

/-! ### The identity law on the comparison of the tensor powers -/

variable (L : Y.Modules) [IsInvertibleModule Y L]

/-! ### The identity functor law -/

variable {L}

/-! ### The composition law -/

section CompLaw

open DCAG.PullbackUnitSection (unitPullbackHom)
open DCAG.SectionRingGeometric (unitComparison unitModule)
open DCAG.TensorSheafSpellingIso (pullbackCompIso unitPullbackHom_eq_pullbackUnitComparison)

open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator_whiskerRight)

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

variable (L : W''.Modules) [IsInvertibleModule W'' L]

/-- Pulling a global section back along a composite is pulling it back twice, read through the
composition law. -/
theorem pullbackSectionHom_comp (M : W''.Modules) (x : Γ(M, ⊤)) :
    pullbackSectionHom f ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (top_le_preimage_top f)
        (pullbackSectionHom g M ⊤ ⊤ (top_le_preimage_top g) x)
      = (((pullbackCompIso f g).app M).inv).app ⊤
          (pullbackSectionHom (f ≫ g) M ⊤ ⊤ (top_le_preimage_top (f ≫ g)) x) :=
  (congrArg
      (fun z => pullbackSectionHom f ((Scheme.Modules.pullback g).obj M) ⊤ ⊤
        (top_le_preimage_top f) z)
      (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq g M
        (top_le_preimage_top g) x)).trans
    ((DCAG.PullbackUnitSection.pullbackSectionHom_top_eq f
          ((Scheme.Modules.pullback g).obj M) (top_le_preimage_top f) _).trans
      ((DCAG.PullbackTensorCoherence.pullbackCompIso_app_inv_pullbackUnit
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) M (op ⊤) x).symm.trans
        (congrArg (fun z => (((pullbackCompIso f g).app M).inv).app ⊤ z)
          (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq (f ≫ g) M
            (top_le_preimage_top (f ≫ g)) x).symm)))

end CompLaw

/-! ### The degree-one coherence of the pullback of a section -/

section DegreeOne

open DCAG.AlgebraicGeometry.MorphismToProjUniversal (unitorPow)

variable {Y' : Scheme.{u}} (j : Y' ⟶ Y) (L : Y.Modules) [IsInvertibleModule Y L]

/-- Evaluating a composite of two morphisms of `𝒪_{Y'}`-modules on a section is evaluating the
second on the value of the first. -/
private theorem hom_app_comp_apply {A₀ B₀ C₀ : Y'.Modules} (p : A₀ ⟶ B₀) (q : B₀ ⟶ C₀)
    (U : Y'.Opens) (x : Γ(A₀, U)) : (p ≫ q).app U x = q.app U (p.app U x) := by
  rw [Scheme.Modules.Hom.comp_app]
  exact CategoryTheory.comp_apply _ _ x

/-- The comparison `j^*(L ^⊗ 1) ⟶ (j^*L) ^⊗ 1` of [Stacks, Tag 01CD] is compatible with the two
left unitors. -/
theorem pullbackNatTensorPowIso_inv_one_comp_unitorPow :
    (pullbackNatTensorPowIso j L 1).inv ≫
        (unitorPow ((Scheme.Modules.pullback j).obj L)).hom
      = (Scheme.Modules.pullback j).map (unitorPow L).hom := by
  rw [pullbackNatTensorPowIso_inv_succ j L 0, pullbackNatTensorPowIso_inv_zero j L]
  exact (Category.assoc _ _ _).trans
    (DCAG.TensorSheafSpellingIso.pullbackCotensorator_leftUnitor Y j L).symm

/-- The left-unitor image of the pullback of a global section `y` of `L ^⊗ 1` is the pullback of
the left-unitor image of `y`. -/
theorem unitorPow_hom_app_pullSection_one (y : Γ(tensorPow L 1, ⊤)) :
    (unitorPow ((Scheme.Modules.pullback j).obj L)).hom.app ⊤ (pullSection j L 1 y)
      = AlgebraicGeometry.pullbackSectionHom j L ⊤ ⊤ (top_le_preimage_top j)
          ((unitorPow L).hom.app ⊤ y) := by
  refine Eq.trans ?_
    ((app_pullbackSectionHom_congr j (pullbackNatTensorPowIso_inv_one_comp_unitorPow j L) y).trans
      ?_)
  · exact (hom_app_comp_apply (pullbackNatTensorPowIso j L 1).inv
      (unitorPow ((Scheme.Modules.pullback j).obj L)).hom ⊤ _).symm
  · exact (DCAG.PullbackUnitSection.pullbackSectionHom_app j (unitorPow L).hom ⊤ ⊤
      (top_le_preimage_top j) y).symm

end DegreeOne

end DCAG.AlgebraicGeometry.ProjTripleFunctorLaws

end
