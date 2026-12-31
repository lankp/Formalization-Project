/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.DerivedPushforward.MorphismsToDirectImageOfKInjective
import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# Direct images and functors corepresented by the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed topoi, and let `G` be an additive functor from the
`𝒪_Y`-modules to an abelian category which is corepresented by `𝒪_Y`, for instance the global
sections as modules over a ring. For a K-injective complex `I` on `X`, the complex `f_* I` computes
`RG`. Hence `RG ∘ Rf_* ≅ R(G ∘ f_*)`.

## Main results

* `AlgebraicGeometry.RingedToposHom.quasiIso_map_of_corepresented`: the functor `G` maps a
  K-injective resolution of `f_* I` to a quasi-isomorphism.
* `AlgebraicGeometry.RingedToposHom.computesSecond_of_corepresented`: the complexes `f_* I` compute
  `RG`.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedPullbackOfToposHom DCAG.Cohomology.LerayOfToposHom
open DCAG.Cohomology.LerayUnbounded

namespace AlgebraicGeometry.RingedToposHom

universe v v' u u' w w'

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  [IsGrothendieckAbelian.{w'} (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]
  (f : RingedToposHom X Y) {C : Type*} [Category* C] [Abelian C]
  (G : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤ C) [G.Additive]
  (T : C ⥤ AddCommGrpCat.{max u' w'}) [T.Additive] [T.PreservesHomology] [T.ReflectsIsomorphisms]
  (e : preadditiveCoyoneda.obj (op (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) ≅ G ⋙ T)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] in
include e in
/-- Let `G` be a functor on the `𝒪_Y`-modules that is corepresented by `𝒪_Y`. If `I` is a
K-injective complex on `X` and `s : f_* I ⟶ J` is a K-injective resolution, then `G(s)` is a
quasi-isomorphism. -/
theorem quasiIso_map_of_corepresented
    (I : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective)
    {J : CochainComplex (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ}
    (s : ((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (hJ : J.IsKInjective) (hs : QuasiIso s) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ T, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := isIso_derivedPullbackComparison_app_single_unit f
  have := DCAG.Injectives.isIso_homologyMap_homComplexPostcomp
    ((CochainComplex.singleFunctor _ 0).obj
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) s n
      (bijective_postcomp_quotient_shift_of_isKInjective f _ I hI s hJ hs n)
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u' w'} (ComplexShape.up ℤ) n)) s).1
      (CochainComplex.HomComplex.isIso_homologyMap_coyonedaComplexMap _ s n)

include e in
/-- Let `G` be a functor on the `𝒪_Y`-modules that is corepresented by `𝒪_Y`. The complexes `f_* I`,
with `I` a K-injective complex on `X`, compute the right derived functor of `G`. -/
theorem computesSecond_of_corepresented [HasDerivedCategory C] :
    ComputesSecond (pushforwardModules f) G := by
  intro I hI
  obtain ⟨J, s, hJ, hs⟩ := DCAG.Cohomology.Localization.enoughKInjectives
    (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  let q := HomotopyCategory.quotient
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)
  have : IsIso ((G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map (q.map s)) :=
    have := quasiIso_map_of_corepresented f G T e I hI s hJ hs
    isIso_Qh_map_quotient_map_of_quasiIso _
  have : IsIso ((totalDerivedUnit G).app (q.obj J)) :=
    DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ _ _ J
  have : IsIso ((DerivedCategory.Qh ⋙ DCAG.DerivedFunctor.totalRightDerived G).map (q.map s)) :=
    inferInstanceAs (IsIso ((DCAG.DerivedFunctor.totalRightDerived G).map
      (DerivedCategory.Qh.map (q.map s))))
  have : IsIso ((totalDerivedUnit G).app
      (((pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≫
      (DerivedCategory.Qh ⋙ DCAG.DerivedFunctor.totalRightDerived G).map (q.map s)) := by
    have h := (totalDerivedUnit G).naturality (q.map s)
    exact h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _
    ((DerivedCategory.Qh ⋙ DCAG.DerivedFunctor.totalRightDerived G).map (q.map s))

end AlgebraicGeometry.RingedToposHom
