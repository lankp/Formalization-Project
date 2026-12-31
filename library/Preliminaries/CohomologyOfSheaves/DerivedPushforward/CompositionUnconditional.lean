/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CompositionUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition

/-!
# The composition isomorphism of derived pushforwards

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The comparison
`R(f ≫ g)_* ⟶ Rf_* ⋙ Rg_*` is an isomorphism. It is the one that corresponds under the adjunctions
to `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. Hence `g_*` computes `Rg_*` on the complexes `f_* I` with `I`
K-injective.

## Main results

* `derivedPullbackCompIsoCanonical_hom_app_comp_comparison`: the isomorphism
  `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is compatible with the comparisons with degreewise pullback.
* `derivedPushforwardCompUnit_comp_derivedPushforwardCompIso`: the two constructions of the
  isomorphism for pushforwards agree.
* `DCAG.Cohomology.DerivedPushforwardComposition.pushforwardComputesDerived`: the pushforward `g_*`
  computes `Rg_*` on the complexes `f_* I`.

## References

* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedPushforwardComposition

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆ u wX wY wZ

section Abstract

variable {KX : Type u₁} [Category.{v₁} KX] {KY : Type u₂} [Category.{v₂} KY]
  {KZ : Type u₃} [Category.{v₃} KZ] {DX : Type u₄} [Category.{v₄} DX]
  {DY : Type u₅} [Category.{v₅} DY] {DZ : Type u₆} [Category.{v₆} DZ]
  {QX : KX ⥤ DX} {QY : KY ⥤ DY} {QZ : KZ ⥤ DZ}
  {pf : KX ⥤ KY} {pg : KY ⥤ KZ} {pgf : KX ⥤ KZ}
  {ppf : KY ⥤ KX} {ppg : KZ ⥤ KY} {ppgf : KZ ⥤ KX}
  {Rf : DX ⥤ DY} {Rg : DY ⥤ DZ} {Rgf : DX ⥤ DZ}
  {Lf : DY ⥤ DX} {Lg : DZ ⥤ DY} {Lgf : DZ ⥤ DX}
  (af : ppf ⊣ pf) (ag : ppg ⊣ pg) (agf : ppgf ⊣ pgf)
  (Af : Lf ⊣ Rf) (Ag : Lg ⊣ Rg) (Agf : Lgf ⊣ Rgf)
  {ηf : pf ⋙ QY ⟶ QX ⋙ Rf} {ηg : pg ⋙ QZ ⟶ QY ⋙ Rg} {ηgf : pgf ⋙ QZ ⟶ QX ⋙ Rgf}
  {εf : QY ⋙ Lf ⟶ ppf ⋙ QX} {εg : QZ ⋙ Lg ⟶ ppg ⋙ QY} {εgf : QZ ⋙ Lgf ⟶ ppgf ⋙ QX}
  (c : pf ⋙ pg ≅ pgf) (d : ppg ⋙ ppf ≅ ppgf)
  (Dpb : Lg ⋙ Lf ≅ Lgf) (Dpf : Rf ⋙ Rg ≅ Rgf)

/-- Suppose given adjunctions for `f`, `g` and `f ≫ g` on categories and on their localizations,
compatible with comparisons `η` and `ε`. If the isomorphisms of the composites of left adjoints are
compatible with `ε`, then the isomorphisms of the composites of right adjoints are compatible with
`η`. -/
theorem compUnit_comp_compIso_of_adjunctions
    (hf : ∀ K : KX, Lf.map (ηf.app K) ≫ Af.counit.app (QX.obj K) =
      εf.app (pf.obj K) ≫ QX.map (af.counit.app K))
    (hg : ∀ M : KY, Lg.map (ηg.app M) ≫ Ag.counit.app (QY.obj M) =
      εg.app (pg.obj M) ≫ QY.map (ag.counit.app M))
    (hgf : ∀ K : KX, Lgf.map (ηgf.app K) ≫ Agf.counit.app (QX.obj K) =
      εgf.app (pgf.obj K) ≫ QX.map (agf.counit.app K))
    (hDpb : ∀ W : KZ, Dpb.hom.app (QZ.obj W) ≫ εgf.app W =
      Lf.map (εg.app W) ≫ εf.app (ppg.obj W) ≫ QX.map (d.hom.app W))
    (hDpf : ∀ (M : DZ) (N : DX) (φ : Lgf.obj M ⟶ N),
      Ag.homEquiv _ _ (Af.homEquiv _ _ (Dpb.hom.app M ≫ φ)) ≫ Dpf.hom.app N =
        Agf.homEquiv M N φ)
    (hdeg : ∀ K : KX, ppf.map (ppg.map (c.inv.app K) ≫ ag.counit.app (pf.obj K)) ≫
      af.counit.app K = d.hom.app (pgf.obj K) ≫ agf.counit.app K)
    (K : KX) :
    (QZ.map (c.inv.app K) ≫ ηg.app (pf.obj K) ≫ Rg.map (ηf.app K)) ≫
        Dpf.hom.app (QX.obj K) = ηgf.app K := by
  have hηgf : ηgf.app K = Agf.homEquiv (QZ.obj (pgf.obj K)) (QX.obj K)
      ((εgf.app (pgf.obj K) ≫ QX.map (agf.counit.app K) :
        Lgf.obj (QZ.obj (pgf.obj K)) ⟶ QX.obj K)) :=
    (Equiv.symm_apply_eq _).mp (by rw [Adjunction.homEquiv_counit]; exact hgf K)
  have hmain : QZ.map (c.inv.app K) ≫ ηg.app (pf.obj K) ≫ Rg.map (ηf.app K) =
      Ag.homEquiv (QZ.obj (pgf.obj K)) (Rf.obj (QX.obj K))
        (Af.homEquiv (Lg.obj (QZ.obj (pgf.obj K))) (QX.obj K)
          (Dpb.hom.app (QZ.obj (pgf.obj K)) ≫
            (εgf.app (pgf.obj K) ≫ QX.map (agf.counit.app K) :
              Lgf.obj (QZ.obj (pgf.obj K)) ⟶ QX.obj K))) := by
    refine (Equiv.symm_apply_eq _).mp ((Equiv.symm_apply_eq _).mp ?_)
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    have hεg := εg.naturality (c.inv.app K)
    have hεf := εf.naturality (ppg.map (c.inv.app K) ≫ ag.counit.app (pf.obj K))
    have hcn := Ag.counit.naturality (ηf.app K)
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hεg hεf hcn
    have step : Lg.map (QZ.map (c.inv.app K) ≫ ηg.app (pf.obj K) ≫ Rg.map (ηf.app K)) ≫
        Ag.counit.app (Rf.obj (QX.obj K)) =
      εg.app (pgf.obj K) ≫
        QY.map (ppg.map (c.inv.app K) ≫ ag.counit.app (pf.obj K)) ≫ ηf.app K := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hcn,
        reassoc_of% (hg (pf.obj K)), reassoc_of% hεg, Functor.map_comp, Category.assoc]
    rw [step, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      hf K, reassoc_of% hεf, ← Functor.map_comp, hdeg K, Functor.map_comp,
      reassoc_of% (hDpb (pgf.obj K))]
  rw [hmain, hDpf, hηgf]

end Abstract

section Degreewise

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The isomorphisms `g^* ⋙ f^* ≅ (f ≫ g)^*` and `(f ≫ g)_* ≅ f_* ⋙ g_*` for sheaves of modules are
compatible with the counits of the three adjunctions. -/
theorem modulePullbackComp_hom_app_comp_counit (A : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePullback f).map ((modulePullback g).map ((modulePushforwardComp f g).inv.app A) ≫
          (modulePullbackPushforwardAdjunction g).counit.app ((modulePushforward f).obj A)) ≫
        (modulePullbackPushforwardAdjunction f).counit.app A =
      (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app ((modulePushforward (f ≫
        g)).obj A) ≫
        (modulePullbackPushforwardAdjunction (f ≫ g)).counit.app A := by
  have h := CategoryTheory.conjugateEquiv_counit_symm
    (modulePullbackPushforwardAdjunction (f ≫ g))
    ((modulePullbackPushforwardAdjunction g).comp (modulePullbackPushforwardAdjunction f))
    (modulePushforwardComp f g).inv A
  dsimp [-RingedSpaceModuleAdjunction.modulePushforwardComp_inv_app] at h
  rw [DCAG.DerivedPullback.Composition.modulePullbackComp, Adjunction.leftAdjointCompIso_hom,
    Adjunction.leftAdjointCompNatTrans]
  simpa [Adjunction.comp_counit_app] using h

/-- `modulePullbackComp_hom_app_comp_counit` on cochain complexes.  Every map in sight is
degreewise, so the identity holds degree by degree. -/
theorem mapHomologicalComplex_pullbackComp_hom_app_comp_counit
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    ((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map
              ((Functor.mapHomologicalComplexCompIso (modulePushforwardComp f g)
                (ComplexShape.up ℤ)).inv.app K) ≫
            (Adjunction.mapHomologicalComplexAdjunction
                (modulePullbackPushforwardAdjunction g) (ComplexShape.up ℤ)).counit.app
              (((modulePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (Adjunction.mapHomologicalComplexAdjunction
            (modulePullbackPushforwardAdjunction f) (ComplexShape.up ℤ)).counit.app K =
      (Functor.mapHomologicalComplexCompIso (DCAG.DerivedPullback.Composition.modulePullbackComp f
        g)
            (ComplexShape.up ℤ)).hom.app
          (((modulePushforward (f ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (Adjunction.mapHomologicalComplexAdjunction
            (modulePullbackPushforwardAdjunction (f ≫ g)) (ComplexShape.up ℤ)).counit.app K :=
  HomologicalComplex.hom_ext _ _ fun n ↦ modulePullbackComp_hom_app_comp_counit f g (K.X n)

/-- The statement of `modulePullbackComp_hom_app_comp_counit` on the unbounded homotopy
categories. -/
theorem mapHomotopyCategory_pullbackComp_hom_app_comp_counit
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
          (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).map
              ((Functor.mapHomotopyCategoryCompIso (modulePushforwardComp f g)
                (ComplexShape.up ℤ)).inv.app K) ≫
            (homotopyPullbackPushforwardAdjunction g).counit.app
              (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        (homotopyPullbackPushforwardAdjunction f).counit.app K =
      (DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f g).hom.app
          (((modulePushforward (f ≫ g)).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        (homotopyPullbackPushforwardAdjunction (f ≫ g)).counit.app K := by
  obtain ⟨K⟩ := K
  exact congrArg (HomotopyCategory.quotient _ _).map
    (mapHomologicalComplex_pullbackComp_hom_app_comp_counit f g K)

end Degreewise

section Resolution

variable {Y Z : RingedSpace.{u, u}} [HasDerivedCategory.{wY} (ModuleSheaves.{u} Y)]
  [HasDerivedCategory.{wZ} (ModuleSheaves.{u} Z)] (g : Y ⟶ Z)
  (Rg : DerivedCategory (ModuleSheaves.{u} Y) ⥤ DerivedCategory (ModuleSheaves.{u} Z))
  (αg : DCAG.Cohomology.DerivedPushforwardComposition.pushforwardToDerivedCategory g ⟶
    DerivedCategory.Qh ⋙ Rg)

/-- Let `s : M ⟶ J` be a quasi-isomorphism to a K-injective complex. The comparison `g_* M ⟶ Rg_* M`
is an isomorphism if and only if `g_* s` is a quasi-isomorphism. -/
theorem isIso_app_iff_quasiIso_mapHomotopyCategory
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso (ModuleSheaves.{u} Y) (ComplexShape.up ℤ))]
    (M : HomotopyCategory (ModuleSheaves.{u} Y) (ComplexShape.up ℤ))
    (J : CochainComplex (ModuleSheaves.{u} Y) ℤ) (hJ : J.IsKInjective)
    (s : M ⟶ (HomotopyCategory.quotient (ModuleSheaves.{u} Y) (ComplexShape.up ℤ)).obj J)
    (hs : HomotopyCategory.quasiIso (ModuleSheaves.{u} Y) (ComplexShape.up ℤ) s) :
    IsIso (αg.app M) ↔
      HomotopyCategory.quasiIso (ModuleSheaves.{u} Z) (ComplexShape.up ℤ)
        (((modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ)).map s) := by
  have hnat := αg.naturality s
  dsimp only [Functor.comp_map] at hnat
  have := isIso_app_of_isKInjective.{u, wY, wZ} g Rg αg J hJ
  have : IsIso (DerivedCategory.Qh.map s) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleSheaves.{u} Y) (ComplexShape.up ℤ)) s hs
  rw [← DerivedCategory.isIso_Qh_map_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h
    have : IsIso (DerivedCategory.Qh.map
        (((modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ)).map s) ≫
          αg.app ((HomotopyCategory.quotient (ModuleSheaves.{u} Y)
            (ComplexShape.up ℤ)).obj J)) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (αg.app _)
  · have := h
    have : IsIso (αg.app M ≫ Rg.map (DerivedCategory.Qh.map s)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (Rg.map (DerivedCategory.Qh.map s))

end Resolution

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` followed by the comparison for `L(f ≫ g)^*` is the
comparison for `Lg^*`, then the one for `Lf^*`, then the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*`. -/
theorem derivedPullbackCompIsoCanonical_hom_app_comp_comparison
    {X Y Z : RingedSpace.{u, u}} [HasDerivedCategory.{wX} (ModuleSheaves.{u} X)]
    [HasDerivedCategory.{wY} (ModuleSheaves.{u} Y)] [HasDerivedCategory.{wZ} (ModuleSheaves.{u} Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)) :
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
      (DerivedCategory.Qh.obj W) ≫
        (derivedPullbackComparison (f ≫ g)).app W =
      (derivedPullback f).map ((derivedPullbackComparison g).app W) ≫
        (derivedPullbackComparison f).app
            (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj W) ≫
          DerivedCategory.Qh.map ((DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f
            g).hom.app W) :=
  (Functor.leftDerived_fac_app (derivedPullback (f ≫ g)) (derivedPullbackComparison (f ≫ g))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ))
      (derivedPullback g ⋙ derivedPullback f)
      (DCAG.DerivedPullback.Composition.derivedPullbackCompCounit f g (derivedPullback f)
        (derivedPullback g)
        (derivedPullbackComparison f) (derivedPullbackComparison g)) W).trans
    (DCAG.DerivedPullback.Composition.derivedPullbackCompCounit_app f g (derivedPullback f)
      (derivedPullback g)
      (derivedPullbackComparison f) (derivedPullbackComparison g) W)

noncomputable section Canonical

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The comparison `(f ≫ g)_* ⟶ Rf_* ⋙ Rg_*` followed by the isomorphism `derivedPushforwardCompIso`
is the comparison `(f ≫ g)_* ⟶ R(f ≫ g)_*`. -/
theorem derivedPushforwardCompUnit_comp_derivedPushforwardCompIso
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    (derivedPushforwardCompUnit f g (derivedPushforward f) (derivedPushforward g)
            (derivedPushforwardUnit f) (derivedPushforwardUnit g)).app K ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso f g).hom.app
          (DerivedCategory.Qh.obj K) =
      (derivedPushforwardUnit (f ≫ g)).app K := by
  rw [derivedPushforwardCompUnit_app.{u, u + 1, u + 1, u + 1} f g (derivedPushforward f)
    (derivedPushforward g) (derivedPushforwardUnit f) (derivedPushforwardUnit g) K]
  exact compUnit_comp_compIso_of_adjunctions
    (homotopyPullbackPushforwardAdjunction f) (homotopyPullbackPushforwardAdjunction g)
    (homotopyPullbackPushforwardAdjunction (f ≫ g)) (derivedAdjunction f) (derivedAdjunction g)
    (derivedAdjunction (f ≫ g))
    (Functor.mapHomotopyCategoryCompIso (modulePushforwardComp f g) (ComplexShape.up ℤ))
    (DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f g)
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso f g)
    (derivedAdjunction_counit_fac f) (derivedAdjunction_counit_fac g)
    (derivedAdjunction_counit_fac (f ≫ g))
    (derivedPullbackCompIsoCanonical_hom_app_comp_comparison f g)
    (derivedAdjunction_comp_homEquiv f g)
    (mapHomotopyCategory_pullbackComp_hom_app_comp_counit f g) K

/-- The composite `Rf_* ⋙ Rg_*`, with the comparison `derivedPushforwardCompUnit`, is a right
derived functor of degreewise pushforward along `f ≫ g`: it is `R(f ≫ g)_*` read through the
isomorphism `derivedPushforwardCompIso`. -/
theorem isRightDerivedFunctor_comp_canonical :
    (derivedPushforward f ⋙ derivedPushforward g).IsRightDerivedFunctor
      (derivedPushforwardCompUnit f g (derivedPushforward f) (derivedPushforward g)
        (derivedPushforwardUnit f) (derivedPushforwardUnit g))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ)) := by
  refine (Functor.isRightDerivedFunctor_iff_of_iso (derivedPushforwardUnit (f ≫ g)) _ _
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso f g).symm ?_).1
      inferInstance
  refine NatTrans.ext (funext fun K ↦ ?_)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom]
  rw [← derivedPushforwardCompUnit_comp_derivedPushforwardCompIso f g K, Category.assoc,
    Iso.hom_inv_id_app]
  simp

/-- For the chosen derived pushforward along `g`, the comparison `g_*(f_* I) ⟶ Rg_*(f_* I)` is an
isomorphism for each K-injective complex `I`. -/
theorem pushforwardComputesDerived_canonical :
    PushforwardComputesDerived.{u, u + 1, u + 1} f g (derivedPushforward g)
      (derivedPushforwardUnit g) :=
  (isIso_derivedPushforwardComparison_iff.{u, u + 1, u + 1, u + 1} f g (derivedPushforward f)
      (derivedPushforward g)
      (derivedPushforward (f ≫ g)) (derivedPushforwardUnit f) (derivedPushforwardUnit g)
      (derivedPushforwardUnit (f ≫ g))).1
    ((Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc (derivedPushforward (f ≫ g))
        (derivedPushforwardUnit (f ≫ g))
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
        (derivedPushforward f ⋙ derivedPushforward g)
        (derivedPushforwardCompUnit f g (derivedPushforward f) (derivedPushforward g)
          (derivedPushforwardUnit f) (derivedPushforwardUnit g))).1
      (isRightDerivedFunctor_comp_canonical f g))

/-- Let `I` be a K-injective complex of `O_X`-modules and `s : f_* I ⟶ J` a quasi-isomorphism to a
K-injective complex. Then `g_* s` is a quasi-isomorphism. -/
theorem quasiIso_mapHomotopyCategory_pushforward_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective)
    (J : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (hJ : J.IsKInjective)
    (s : ((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X))
            (ComplexShape.up ℤ)).obj I) ⟶
        (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).obj J)
    (hs : HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) s) :
    HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)
      (((modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ)).map s) := by
  rw [← isIso_app_iff_quasiIso_mapHomotopyCategory.{u, u + 1, u + 1} g (derivedPushforward g)
    (derivedPushforwardUnit g) _ J hJ s hs]
  exact pushforwardComputesDerived_canonical f g I hI

end Canonical

section General

variable {X Y Z : RingedSpace.{u, u}}
  [HasDerivedCategory.{wX} (ModuleSheaves.{u} X)]
  [HasDerivedCategory.{wY} (ModuleSheaves.{u} Y)]
  [HasDerivedCategory.{wZ} (ModuleSheaves.{u} Z)]
  (f : X ⟶ Y) (g : Y ⟶ Z)
  (Rf : DerivedCategory (ModuleSheaves.{u} X) ⥤ DerivedCategory (ModuleSheaves.{u} Y))
  (Rg : DerivedCategory (ModuleSheaves.{u} Y) ⥤ DerivedCategory (ModuleSheaves.{u} Z))
  (Rgf : DerivedCategory (ModuleSheaves.{u} X) ⥤ DerivedCategory (ModuleSheaves.{u} Z))
  (αf : DCAG.Cohomology.DerivedPushforwardComposition.pushforwardToDerivedCategory f ⟶
    DerivedCategory.Qh ⋙ Rf)
  (αg : DCAG.Cohomology.DerivedPushforwardComposition.pushforwardToDerivedCategory g ⟶
    DerivedCategory.Qh ⋙ Rg)
  (αgf : DCAG.Cohomology.DerivedPushforwardComposition.pushforwardToDerivedCategory (f ≫ g) ⟶
    DerivedCategory.Qh ⋙ Rgf)

omit [HasDerivedCategory.{wX} (ModuleSheaves.{u} X)] in
/-- For every right derived functor `Rg_*` of degreewise pushforward along `g`, the comparison
`g_*(f_* I) ⟶ Rg_*(f_* I)` is an isomorphism for each K-injective complex `I` of `O_X`-modules. -/
theorem pushforwardComputesDerived
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso (ModuleSheaves.{u} Y) (ComplexShape.up ℤ))] :
    PushforwardComputesDerived f g Rg αg := by
  intro I hI
  obtain ⟨J, s, hJ, hs⟩ :=
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective Y
    (((modulePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  have hmem : HomotopyCategory.quasiIso (ModuleSheaves.{u} Y) (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient (ModuleSheaves.{u} Y) (ComplexShape.up ℤ)).map s) := by
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; exact hs
  exact (isIso_app_iff_quasiIso_mapHomotopyCategory.{u, wY, wZ} g Rg αg _ J hJ
      ((HomotopyCategory.quotient (ModuleSheaves.{u} Y) (ComplexShape.up ℤ)).map s) hmem).2
    (quasiIso_mapHomotopyCategory_pushforward_of_isKInjective f g I hI J hJ _ hmem)

end General

noncomputable section CanonicalFree

variable {X Y Z : RingedSpace.{u, u}} [HasDerivedCategory.{wX} (ModuleSheaves.{u} X)]
  [HasDerivedCategory.{wY} (ModuleSheaves.{u} Y)] [HasDerivedCategory.{wZ} (ModuleSheaves.{u} Z)]
  (f : X ⟶ Y) (g : Y ⟶ Z)

end CanonicalFree

end DCAG.Cohomology.DerivedPushforwardComposition

end
