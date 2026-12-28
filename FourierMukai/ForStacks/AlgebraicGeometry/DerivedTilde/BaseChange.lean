/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.OpenImmersionSpec
public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.MapDerivedCategoryModelComp
public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedTilde.GlobalSections
public import StacksFrontier.CategoryTheory.Shift.Mates
public import StacksFrontier.Homology.PseudoCoherentRelative.TildeOpenImmersion
public import StacksFrontier.Homology.Tor.FlatDerivedExtensionScalars
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionCommShift

/-!
# Derived global sections and restriction to a smaller affine open subset

For an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$ and $E$ in
$D(\mathcal{O}_{\operatorname{Spec} R})$, the base change map
$R' \otimes^{\mathbf{L}}_R R\Gamma(\operatorname{Spec} R, E) \to
R\Gamma(\operatorname{Spec} R', E|_{\operatorname{Spec} R'})$ is constructed.  It is natural in $E$,
commutes with the shifts, and is an isomorphism if $E$ has quasi-coherent cohomology sheaves.

## Main definitions

* `AlgebraicGeometry.derivedGlobalSectionsBaseChange`: the base change map.

## Main results

* `AlgebraicGeometry.instCommShiftTildeSectionsAdjunction`: the adjunction between $M \mapsto
  \widetilde{M}$ and $R\Gamma(\operatorname{Spec} R, -)$ commutes with the shifts.
* `AlgebraicGeometry.tildeSectionsAdjunction_unit_app_Q`: the unit of this adjunction on complexes.
* `AlgebraicGeometry.isIso_derivedGlobalSectionsBaseChange_app`: the base change map is an
  isomorphism on objects with quasi-coherent cohomology sheaves.

## References

* [Stacks, Tags 06Z0, 01I8]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable (R : CommRingCat.{u})

/-- The comparison $\Gamma(X, M) \to R\Gamma(X, M)$ for complexes of modules on a scheme over $A$
is induced by the unit of the right derived functor $R\Gamma(X, -)$. -/
theorem globalSectionsComplexComparisonNatTrans_eq {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    globalSectionsComplexComparisonNatTrans f =
      Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).inv ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight
          (((globalSectionsOver f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv)
          DerivedCategory.Qh ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ))
          (derivedGlobalSectionsOverUnit f) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (DerivedCategory.quotientCompQhIso X.Modules).hom
          (derivedGlobalSectionsOver f) :=
  rfl

/-- The comparison $\Gamma(X, M) \to R\Gamma(X, M)$ for complexes of modules on a scheme over $A$
commutes with the shifts. -/
instance instCommShiftGlobalSectionsComplexComparison {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) : NatTrans.CommShift (globalSectionsComplexComparisonNatTrans f) ℤ := by
  have := Functor.IsRightDerivedFunctor.natTrans_commShift (derivedGlobalSectionsOver f)
    (derivedGlobalSectionsOverUnit f)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ
  rw [globalSectionsComplexComparisonNatTrans_eq]
  infer_instance

/-- The adjunction between $M \mapsto \widetilde{M}$ and $R\Gamma(\operatorname{Spec} R, -)$ on
derived categories ([Stacks, Tag 06Z0]).  It is an abbreviation so that
the lemmas on `CategoryTheory.Adjunction` apply. -/
abbrev tildeSectionsAdjunction := (derivedTildeGlobalSectionsAdjunction R).val

/-- The adjunction between $M \mapsto \widetilde{M}$ and $\Gamma(\operatorname{Spec} R, -)$,
Mathlib's `AlgebraicGeometry.tilde.adjunction`, for the global sections functor of AxiomMath's
derived global sections. -/
def tildeGlobalSectionsOverAdjunction :
    tilde.functor R ⊣ globalSectionsOver (𝟙 (Spec R)) := tilde.adjunction (R := R)

/-- The adjunction `tildeGlobalSectionsOverAdjunction` on complexes, term by term. -/
def tildeSectionsComplexAdjunction : (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⊣
    (globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Adjunction.mapHomologicalComplexAdjunction (tildeGlobalSectionsOverAdjunction R)
    (ComplexShape.up ℤ)

/-- The counit of `tildeSectionsComplexAdjunction` in degree $i$. -/
theorem tildeSectionsComplexAdjunction_counit_app_f (K : CochainComplex (Spec R).Modules ℤ)
    (i : ℤ) : ((tildeSectionsComplexAdjunction R).counit.app K).f i =
      (tildeGlobalSectionsOverAdjunction R).counit.app (K.X i) := by
  simp [tildeSectionsComplexAdjunction, Adjunction.mapHomologicalComplexAdjunction]

/-- On a complex $M$ of modules, the unit of the derived adjunction is the termwise unit, followed
by the comparison $\Gamma \to R\Gamma$. -/
theorem tildeSectionsAdjunction_unit_app_Q (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tildeSectionsAdjunction R).unit.app (DerivedCategory.Q.obj M) ≫
        (derivedGlobalSectionsOver (𝟙 (Spec R))).map ((derivedTildeFactors R).hom.app M) =
      DerivedCategory.Q.map ((tildeSectionsComplexAdjunction R).unit.app M) ≫
        globalSectionsComplexComparison (𝟙 (Spec R))
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) := by
  have h4 := (derivedTildeGlobalSectionsAdjunction R).property M
  refine h4.trans (congrArg (DerivedCategory.Q.map · ≫ _) ?_)
  ext i x
  simp [tildeGlobalSectionsComplexUnit, tildeSectionsComplexAdjunction,
    tildeGlobalSectionsOverAdjunction,
    moduleSpecΓIsoGlobalSectionsOver]
  rfl

/-- The adjunction `tildeSectionsAdjunction` commutes with the shifts
(`CategoryTheory.Adjunction.commShift_of_isLeftDerivedFunctor`). -/
instance instCommShiftTildeSectionsAdjunction : (tildeSectionsAdjunction R).CommShift ℤ := by
  have : (tildeSectionsComplexAdjunction R).CommShift ℤ := by
    unfold tildeSectionsComplexAdjunction
    infer_instance
  have h : Functor.IsLeftDerivedFunctor (derivedTilde R ⋙
        (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι) (derivedTildeFactors R).hom
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (derivedTildeFactors R)
  have h2 : NatTrans.CommShift (globalSectionsComplexComparisonNatTrans (𝟙 (Spec R))) ℤ :=
    instCommShiftGlobalSectionsComplexComparison (A := R) (𝟙 (Spec R))
  have h3 : NatTrans.CommShift (derivedTildeFactors R).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q
      (derivedTildeCompι R).hom ≫ (tilde.functor R).mapDerivedCategoryFactors.hom) ℤ)
  exact Adjunction.commShift_of_isLeftDerivedFunctor (tildeSectionsComplexAdjunction R)
    (tildeSectionsAdjunction R) (derivedTildeFactors R).hom
    (globalSectionsComplexComparisonNatTrans (𝟙 (Spec R)))
    (fun M ↦ by
      rw [globalSectionsComplexComparisonNatTrans_app]
      exact tildeSectionsAdjunction_unit_app_Q R M) ℤ
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) h3

variable {R} {R' : CommRingCat.{u}}

/-- For a flat ring map $f \colon A \to B$ and a complex $P$ of $A$-modules, the isomorphism of
$B \otimes^{\mathbf{L}}_A P$ with the class of the complex $B \otimes_A P$ is the comparison
$B \otimes^{\mathbf{L}}_A P \to B \otimes_A P$. -/
theorem flatDerivedExtensionScalarsIso_hom_app_Q {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    haveI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso f hf).hom.app
        (DerivedCategory.Q.obj P) ≫
      (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom.app P =
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      f).comparison.app P := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have h :=
    RingTheory.TorIndependence.totalDerivedExtensionScalarsIsoMapDerivedCategory_app_comp_factors f
      (ModuleCat.extendScalars.{u, u, u} f) (Iso.refl _) P
  have h5 : (RingTheory.TorIndependence.mapHomologicalComplexIsoOfExtendScalars f
      (ModuleCat.extendScalars.{u, u, u} f) (Iso.refl _)).hom.app P = 𝟙 _ := by
    refine (congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_id _)
    ext i : 1
    rfl
  rw [h5] at h
  exact h.trans (Category.comp_id _)

/-- For a flat ring map $f \colon R \to R'$, the isomorphism of $R' \otimes^{\mathbf{L}}_R -$ with
the functor induced by the exact functor $R' \otimes_R -$ commutes with the shifts. -/
theorem commShift_flatDerivedExtensionScalarsIso_hom (f : R →+* R') (hf : f.Flat) :
    haveI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    NatTrans.CommShift (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso f hf).hom ℤ := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
  refine NatTrans.commShift_of_whiskerLeft DerivedCategory.Q _ ?_
  let κ : DerivedCategory.Q ⋙ D.functor ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := D.comparison
  have h1 : NatTrans.CommShift κ ℤ := D.comparison_commShift
  have h2 : NatTrans.CommShift (κ ≫
    (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.inv) ℤ := inferInstance
  convert h2 using 1
  ext P
  exact (Iso.eq_comp_inv ((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.app P)).2
    (flatDerivedExtensionScalarsIso_hom_app_Q f hf P)

/-! ### The base change map -/

variable (a : R ⟶ R') [IsOpenImmersion (Spec.map a)]

/-- If $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$ is an open immersion, the isomorphism
$(R' \otimes^{\mathbf{L}}_R M)^{\sim} \cong \widetilde{M}|_{\operatorname{Spec} R'}$ on $D(R)$,
induced by `Stacks.AffineTilde.tildeRestrictIso`. -/
def extensionTildeHom :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} a.hom).functor ⋙
      derivedTilde R' ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R').Modules)
          (SheafOfModules.isQuasicoherent (Spec R').ringCatSheaf)).ι ⟶
    (derivedTilde R ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι) ⋙
      (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory :=
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (CommRingCat.flat_of_isOpenImmersion_specMap a)
  Functor.whiskerRight (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso a.hom
      (CommRingCat.flat_of_isOpenImmersion_specMap a)).hom _ ≫
    Functor.whiskerLeft _ (derivedTildeCompι R').hom ≫
    Functor.mapDerivedCategoryCompHom (Stacks.AffineTilde.tildeRestrictIso a).inv ≫
    (Functor.mapDerivedCategoryCompIso (tilde.functor R)
      (Scheme.Modules.restrictFunctor (Spec.map a))).inv ≫
    Functor.whiskerRight (derivedTildeCompι R).inv _

/-- The isomorphism `extensionTildeHom` at an object of $D(R)$, as a composite. -/
theorem extensionTildeHom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    haveI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (CommRingCat.flat_of_isOpenImmersion_specMap a)
    (extensionTildeHom a).app M =
      (derivedTilde R' ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R').Modules)
          (SheafOfModules.isQuasicoherent (Spec R').ringCatSheaf)).ι).map
        ((RingTheory.TorIndependence.flatDerivedExtensionScalarsIso a.hom
          (CommRingCat.flat_of_isOpenImmersion_specMap a)).hom.app _) ≫
        (derivedTildeCompι R').hom.app _ ≫
        ((Functor.mapDerivedCategoryCompHom (Stacks.AffineTilde.tildeRestrictIso a).inv).app _ ≫
          (Functor.mapDerivedCategoryCompIso (tilde.functor R)
            (Scheme.Modules.restrictFunctor (Spec.map a))).inv.app _) ≫
        (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.map
          ((derivedTildeCompι R).inv.app _) := by
    simp only [extensionTildeHom, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.assoc]

/-- The morphism `extensionTildeHom` is an isomorphism. -/
instance instIsIsoExtensionTildeHom : IsIso (extensionTildeHom a) := by
  unfold extensionTildeHom
  infer_instance

/-- `extensionTildeHom` commutes with the shifts. -/
instance instCommShiftExtensionTildeHom : NatTrans.CommShift (extensionTildeHom a) ℤ := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (CommRingCat.flat_of_isOpenImmersion_specMap a)
  have := commShift_flatDerivedExtensionScalarsIso_hom a.hom
    (CommRingCat.flat_of_isOpenImmersion_specMap a)
  dsimp only [extensionTildeHom]
  infer_instance

/-- For an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$, the base change map
$R' \otimes^{\mathbf{L}}_R R\Gamma(\operatorname{Spec} R, E) \to R\Gamma(\operatorname{Spec} R',
E|_{\operatorname{Spec} R'})$, natural in $E$: the mate of `extensionTildeHom`. -/
def derivedGlobalSectionsBaseChange :
    derivedGlobalSectionsOver (𝟙 (Spec R)) ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          a.hom).functor ⟶
      (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory ⋙
      derivedGlobalSectionsOver (𝟙 (Spec R')) :=
  mateEquiv (tildeSectionsAdjunction R) (tildeSectionsAdjunction R')
    (TwoSquare.mk _ _ _ _ (extensionTildeHom a))

/-- The base change map commutes with the shifts. -/
instance instCommShiftDerivedGlobalSectionsBaseChange :
    NatTrans.CommShift (derivedGlobalSectionsBaseChange a) ℤ :=
  NatTrans.commShift_mateEquiv _ _ _

/-- The base change map is an isomorphism at the objects with quasi-coherent cohomology sheaves
([Stacks, Tag 06Z0]). -/
theorem isIso_derivedGlobalSectionsBaseChange_app (E : DerivedCategory (Spec R).Modules)
    (hE : ∀ n, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent) :
    IsIso ((derivedGlobalSectionsBaseChange a).app E) := by
  have h1 := StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_unit R'
  have h2 : IsIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app E) :=
    StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_counit_app R ⟨E, hE⟩
  have h3 : (derivedGlobalSectionsBaseChange a).app E =
      (tildeSectionsAdjunction R').unit.app _ ≫
        (derivedGlobalSectionsOver (𝟙 (Spec R'))).map ((extensionTildeHom a).app _ ≫
          (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.map
            ((tildeSectionsAdjunction R).counit.app E)) := by
    simp [derivedGlobalSectionsBaseChange, mateEquiv_apply]
  rw [h3]
  infer_instance

end AlgebraicGeometry
