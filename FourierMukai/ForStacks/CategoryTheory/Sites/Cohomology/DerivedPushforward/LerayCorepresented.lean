/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.LerayForUnboundedGlobalSectionsOfToposHom

/-!
# Direct images and functors corepresented by the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed topoi, and let `G` be an additive functor from the
`𝒪_Y`-modules to an abelian category which is corepresented by `𝒪_Y`, for instance the global
sections as modules over a ring. AxiomMath proves for the functor of global sections that the
complexes `f_*I`, with `I` K-injective, compute the right derived functor. This file states it for
`G`; hence `RG ∘ Rf_* ≅ R(G ∘ f_*)`.

## Main results

* `AlgebraicGeometry.RingedToposHom.quasiIso_map_of_corepresented`: the functor `G` maps a
  K-injective resolution of `f_*I` to a quasi-isomorphism.
* `AlgebraicGeometry.RingedToposHom.computesSecond_of_corepresented`: the complexes `f_*I` compute
  `RG`.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.DerivedPullbackOfToposHom Stacks.Cohomology.LerayOfToposHom
open Stacks.Cohomology.LerayUnbounded

namespace AlgebraicGeometry.RingedToposHom

universe v v' u u' w w'

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- A quasi-isomorphism of complexes is an isomorphism in the derived category. -/
private theorem isIso_qh_map_of_quasiIso {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (t : K ⟶ L) (ht : QuasiIso t) :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map t)) := by
  rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff]
  exact ht

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))]
  [IsGrothendieckAbelian.{w'} (SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))]
  (f : RingedToposHom X Y) {C : Type*} [Category* C] [Abelian C]
  (G : SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⥤ C) [G.Additive]
  (T : C ⥤ AddCommGrpCat.{max u' w'}) [T.Additive] [T.PreservesHomology] [T.ReflectsIsomorphisms]
  (e : preadditiveCoyoneda.obj (op (SheafOfModules.unit
    (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))) ≅ G ⋙ T)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))] in
include e in
/-- Let `G` be a functor on the `𝒪_Y`-modules that is corepresented by `𝒪_Y`. If `I` is a
K-injective complex on `X` and `s : f_*I ⟶ J` is a K-injective resolution, then `G(s)` is a
quasi-isomorphism. -/
theorem quasiIso_map_of_corepresented
    (I : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective)
    {J : CochainComplex (SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ}
    (s : ((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (hJ : J.IsKInjective) (hs : QuasiIso s) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ T, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := isIso_derivedPullbackComparison_app_single_unit f
  have := Stacks.Injectives.isIso_homologyMap_homComplexPostcomp
    ((CochainComplex.singleFunctor _ 0).obj
      (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))) s n
      (bijective_postcomp_quotient_shift_of_isKInjective f _ I hI s hJ hs n)
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u' w'} (ComplexShape.up ℤ) n)) s).1
      (CochainComplex.HomComplex.isIso_homologyMap_coyonedaComplexMap _ s n)

include e in
/-- Let `G` be a functor on the `𝒪_Y`-modules that is corepresented by `𝒪_Y`. The complexes `f_*I`,
with `I` a K-injective complex on `X`, compute the right derived functor of `G`. -/
theorem computesSecond_of_corepresented [HasDerivedCategory C] :
    ComputesSecond (pushforwardModules f) G := by
  intro I hI
  obtain ⟨J, s, hJ, hs⟩ := Stacks.Cohomology.Localization.enoughKInjectives
    (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  refine isIso_of_comp_sq ((totalDerivedUnit G).naturality
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))
    (isIso_qh_map_of_quasiIso _ (quasiIso_map_of_corepresented f G T e I hI s hJ hs)) ?_ ?_
  · have := hJ
    exact Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ _ _ J
  · have := isIso_qh_map_of_quasiIso s hs
    exact ((Stacks.DerivedFunctor.totalRightDerived G).mapIso (asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s)))).isIso_hom

end AlgebraicGeometry.RingedToposHom
