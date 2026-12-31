/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The class of a morphism into a K-injective complex

Let `(C, O)` be a ringed site, `L` a complex of `O`-modules and `I` a K-injective complex. A
morphism of complexes `f : L ⟶ I` is a cocycle of degree zero among the global sections of
`SheafHom(L, I)`. The isomorphism `H⁰(Γ(SheafHom(L, I))) ≅ Hom_{D(O)}(L, I)` sends its class to
`Q(f)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalHomSection`, `globalHomCocycle`, `globalHomologyClass`: the
  global section, the cocycle and the cohomology class of `f`.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_globalHomologyClass`:
  the value of the isomorphism on the class of `f`.
* `AlgebraicGeometry.RingedSite.homologyMap_globalHomologyClass`: morphisms of complexes which match
  the global sections of `f` and `g` match their classes.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex

universe u v

section General

variable {C : Type v} [Category.{u} C] [Preadditive C]

/-- The class of the cocycle of `f : K ⟶ I`, as a morphism `K ⟶ I⟦0⟧ ≅ I` of the homotopy category,
is the image of `f`. -/
@[sga "2 V 1.1" "Degree-zero clause"]
theorem homAddEquiv_mk_ofHom_comp_shiftFunctorZero {K I : CochainComplex C ℤ} (f : K ⟶ I) :
    CohomologyClass.homAddEquiv (CohomologyClass.mk (Cocycle.ofHom f)) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app I) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f := by
  rw [CohomologyClass.homAddEquiv_apply, CohomologyClass.toHom_mk, ← Functor.map_comp]
  congr 1
  ext p
  simp [Cocycle.equivHomShift_symm_apply, Cocycle.homOf, Cochain.rightShift_v,
    CochainComplex.shiftFunctorZero_hom_app_f]

/-- The class of the cycle `w` of `Hom(K, M)` with underlying cochain `f` is the class of `f`. -/
private theorem homologyAddEquiv_homologyπ {K M : CochainComplex C ℤ} (f : K ⟶ M)
    (w : ((K.HomComplex M).sc 0).cycles)
    (hw : ((K.HomComplex M).sc 0).iCycles w = Cochain.ofHom f) :
    homologyAddEquiv K M 0 (((K.HomComplex M).sc 0).homologyπ w) =
      CohomologyClass.mk (Cocycle.ofHom f) :=
  (ConcreteCategory.congr_hom
      (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom ((K.HomComplex M).sc 0)
        (leftHomologyData K M 0)) w).trans
    (congrArg CohomologyClass.mk (Subtype.ext
      ((ConcreteCategory.congr_hom (leftHomologyData K M 0).cyclesIso_hom_comp_i w).trans hw)))

/-- Let `φ` be an isomorphism of a complex `G` of abelian groups with the complex `Hom(K, M)`,
lifted to a larger universe. If `φ` sends the cycle `z` of degree zero to the cochain of
`f : K ⟶ M`, then it sends the class of `z` to the class of `f`. -/
theorem homologyAddEquiv_mapHomologyIso_homologyπ {K M : CochainComplex C ℤ}
    (G : CochainComplex AddCommGrpCat.{u} ℤ)
    (φ : G ≅ (AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (K.HomComplex M))
    (f : K ⟶ M) (z : G.cycles 0)
    (hz : φ.hom.f 0 (G.iCycles 0 z) = ULift.up (Cochain.ofHom f)) :
    homologyAddEquiv K M 0
        (AddEquiv.ulift ((((K.HomComplex M).sc 0).mapHomologyIso
          AddCommGrpCat.uliftFunctor.{u}).hom
            (HomologicalComplex.homologyMap φ.hom 0 (G.homologyπ 0 z)))) =
      CohomologyClass.mk (Cocycle.ofHom f) := by
  obtain ⟨w, hw⟩ : ∃ w, (((K.HomComplex M).sc 0).mapCyclesIso
      AddCommGrpCat.uliftFunctor.{u}).hom (HomologicalComplex.cyclesMap φ.hom 0 z) =
      ULift.up w := ⟨_, rfl⟩
  have h1 : HomologicalComplex.homologyMap φ.hom 0 (G.homologyπ 0 z) =
      ((AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.HomComplex M)).homologyπ 0 (HomologicalComplex.cyclesMap φ.hom 0 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ.hom 0) z
  have h2 : (((K.HomComplex M).sc 0).mapHomologyIso AddCommGrpCat.uliftFunctor.{u}).hom
        (((AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (K.HomComplex M)).homologyπ 0 (HomologicalComplex.cyclesMap φ.hom 0 z)) =
      ULift.up (((K.HomComplex M).sc 0).homologyπ w) :=
    (ConcreteCategory.congr_hom
        (ShortComplex.homologyπ_comp_mapHomologyIso_hom ((K.HomComplex M).sc 0)
          AddCommGrpCat.uliftFunctor.{u}) (HomologicalComplex.cyclesMap φ.hom 0 z)).trans
      (congrArg (ConcreteCategory.hom (AddCommGrpCat.uliftFunctor.{u}.map
        ((K.HomComplex M).sc 0).homologyπ)) hw)
  have h3 : ULift.up (((K.HomComplex M).sc 0).iCycles w) =
      ((AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.HomComplex M)).iCycles 0 (HomologicalComplex.cyclesMap φ.hom 0 z) :=
    (congrArg (ConcreteCategory.hom (AddCommGrpCat.uliftFunctor.{u}.map
          ((K.HomComplex M).sc 0).iCycles)) hw).symm.trans
      (ConcreteCategory.congr_hom
        (ShortComplex.mapCyclesIso_hom_iCycles ((K.HomComplex M).sc 0)
          AddCommGrpCat.uliftFunctor.{u}) (HomologicalComplex.cyclesMap φ.hom 0 z))
  have hi : ((K.HomComplex M).sc 0).iCycles w = Cochain.ofHom f :=
    congrArg ULift.down (h3.trans ((ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i φ.hom 0) z).trans hz))
  rw [h1, h2]
  exact homologyAddEquiv_homologyπ f w hi

end General

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

/-- The bijection between the morphisms into a K-injective complex in the homotopy category and in
the derived category sends the class of `f` to `Q(f)`. -/
theorem homotopyHomDerivedCategoryEquiv_quotient_map {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C] {K I : CochainComplex C ℤ} [I.IsKInjective] (f : K ⟶ I) :
    homotopyHomDerivedCategoryEquiv K I
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) =
      DerivedCategory.Q.map f := by
  rw [homotopyHomDerivedCategoryEquiv_apply]
  simp only [Iso.app_inv, Iso.app_hom, Category.assoc,
    DerivedCategory.quotientCompQhIso_hom_naturality, Iso.inv_hom_id_app_assoc]

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (L I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- The global section of `SheafHom(L, I)` in degree zero given by a morphism of complexes `f`. -/
def globalHomSection (f : L ⟶ I) :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).X 0 :=
  (sheafHomComplex X L I).globalSectionsIso.inv.f 0 (ULift.up (Cochain.ofHom f))

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The cochain of the global section of `f` is the cochain of `f`. -/
theorem globalSectionsIso_globalHomSection (f : L ⟶ I) :
    (sheafHomComplex X L I).globalSectionsIso.hom.f 0 (globalHomSection X L I f) =
      ULift.up (Cochain.ofHom f) :=
  ConcreteCategory.congr_hom
    (congrArg (fun ψ ↦ HomologicalComplex.Hom.f ψ 0)
      (sheafHomComplex X L I).globalSectionsIso.inv_hom_id)
    (ULift.up (Cochain.ofHom f))

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The components of the cochain of the global section of `f` are those of `f`. -/
theorem globalHomSection_v (f : L ⟶ I) (p : ℤ) :
    ((sheafHomComplex X L I).globalSectionsIso.hom.f 0
        (globalHomSection X L I f)).down.v p p (add_zero p) = f.f p := by
  rw [globalSectionsIso_globalHomSection]
  exact Cochain.ofHom_v f p

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The global section of `f` is a cocycle. -/
theorem d_globalHomSection (f : L ⟶ I) :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).d 0 ((ComplexShape.up ℤ).next 0)
      (globalHomSection X L I f) = 0 := by
  have hcomm : (globalSectionsComplex X (sheafHomComplex X L I).obj).d 0
        ((ComplexShape.up ℤ).next 0) (globalHomSection X L I f) =
      (sheafHomComplex X L I).globalSectionsIso.inv.f ((ComplexShape.up ℤ).next 0)
        (((AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (L.HomComplex I)).d 0 ((ComplexShape.up ℤ).next 0) (ULift.up (Cochain.ofHom f))) :=
    ConcreteCategory.congr_hom
      ((sheafHomComplex X L I).globalSectionsIso.inv.comm 0 ((ComplexShape.up ℤ).next 0))
      (ULift.up (Cochain.ofHom f))
  have hδ : ((AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (L.HomComplex I)).d 0 ((ComplexShape.up ℤ).next 0) (ULift.up (Cochain.ofHom f)) = 0 :=
    congrArg ULift.up (δ_ofHom f)
  rw [hcomm, hδ, map_zero]

/-- The cycle of degree zero of `Γ(SheafHom(L, I))` given by a morphism of complexes `f`. -/
def globalHomCocycle (f : L ⟶ I) :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).cycles 0 :=
  ((globalSectionsComplex X (sheafHomComplex X L I).obj).sc 0).abCyclesIso.inv
    ⟨globalHomSection X L I f, d_globalHomSection X L I f⟩

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The cycle of `f` is the global section of `f`. -/
theorem iCycles_globalHomCocycle (f : L ⟶ I) :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).iCycles 0
        (globalHomCocycle X L I f) =
      globalHomSection X L I f :=
  ((globalSectionsComplex X (sheafHomComplex X L I).obj).sc 0).abCyclesIso_inv_apply_iCycles
    ⟨globalHomSection X L I f, d_globalHomSection X L I f⟩

/-- The class in `H⁰(Γ(SheafHom(L, I)))` of a morphism of complexes `f`. -/
def globalHomologyClass (f : L ⟶ I) :
    (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0 :=
  (globalSectionsComplex X (sheafHomComplex X L I).obj).homologyπ 0 (globalHomCocycle X L I f)

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `H⁰(Γ(SheafHom(L, I))) ≅ H⁰(Hom(L, I))` sends the class of a cycle with the
cochain of `f` to the class of `f`. -/
theorem homologyAddEquiv_globalHomologyClassEquiv_homologyπ (f : L ⟶ I)
    (z : (globalSectionsComplex X (sheafHomComplex X L I).obj).cycles 0)
    (hz : (sheafHomComplex X L I).globalSectionsIso.hom.f 0
        ((globalSectionsComplex X (sheafHomComplex X L I).obj).iCycles 0 z) =
      ULift.up (Cochain.ofHom f)) :
    homologyAddEquiv L I 0
        (globalHomologyClassEquiv X L I 0
          ((globalSectionsComplex X (sheafHomComplex X L I).obj).homologyπ 0 z)) =
      CohomologyClass.mk (Cocycle.ofHom f) := by
  rw [globalHomologyClassEquiv_apply]
  exact homologyAddEquiv_mapHomologyIso_homologyπ _
    (sheafHomComplex X L I).globalSectionsIso f z hz

/-- The isomorphism `H⁰(Γ(SheafHom(L, I))) ≅ Hom_{D(O)}(L, I)` sends the class of a cycle with the
cochain of `f` to `Q(f)`. -/
theorem sheafHomGlobalHomologyEquivDerivedCategoryHom_homologyπ [I.IsKInjective] (f : L ⟶ I)
    (z : (globalSectionsComplex X (sheafHomComplex X L I).obj).cycles 0)
    (hz : (sheafHomComplex X L I).globalSectionsIso.hom.f 0
        ((globalSectionsComplex X (sheafHomComplex X L I).obj).iCycles 0 z) =
      ULift.up (Cochain.ofHom f)) :
    sheafHomGlobalHomologyEquivDerivedCategoryHom X L I
        ((globalSectionsComplex X (sheafHomComplex X L I).obj).homologyπ 0 z) =
      DerivedCategory.Q.map f := by
  rw [sheafHomGlobalHomologyEquivDerivedCategoryHom_apply X L I _,
    sheafHomGlobalHomotopyCategoryHom_eq_globalHomologyClassEquiv X L I _,
    homologyAddEquiv_globalHomologyClassEquiv_homologyπ X L I f z hz]
  simp only [Category.id_comp, Iso.app_hom]
  rw [homAddEquiv_mk_ofHom_comp_shiftFunctorZero,
    homotopyHomDerivedCategoryEquiv_quotient_map]

/-- The isomorphism `H⁰(Γ(SheafHom(L, I))) ≅ Hom_{D(O)}(L, I)` sends the class of `f` to `Q(f)`. -/
theorem sheafHomGlobalHomologyEquivDerivedCategoryHom_globalHomologyClass
    [I.IsKInjective] (f : L ⟶ I) :
    sheafHomGlobalHomologyEquivDerivedCategoryHom X L I (globalHomologyClass X L I f) =
      DerivedCategory.Q.map f :=
  sheafHomGlobalHomologyEquivDerivedCategoryHom_homologyπ X L I f (globalHomCocycle X L I f)
    ((congrArg ((sheafHomComplex X L I).globalSectionsIso.hom.f 0)
      (iCycles_globalHomCocycle X L I f)).trans (globalSectionsIso_globalHomSection X L I f))

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
variable {L I} in
/-- If `φ : SheafHom(L, I) ⟶ SheafHom(L', I')` sends the global section of `f` to that of `g`, then
it sends the class of `f` to that of `g`. -/
lemma homologyMap_globalHomologyClass
    {L' I' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (φ : (sheafHomComplex X L I).obj ⟶ (sheafHomComplex X L' I').obj) (f : L ⟶ I) (g : L' ⟶ I')
    (h : (globalSectionsComplexMap X φ).f 0 (globalHomSection X L I f) =
      globalHomSection X L' I' g) :
    HomologicalComplex.homologyMap (globalSectionsComplexMap X φ) 0
        (globalHomologyClass X L I f) = globalHomologyClass X L' I' g := by
  dsimp only [globalHomologyClass]
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  congr 1
  apply (AddCommGrpCat.mono_iff_injective
    ((globalSectionsComplex X (sheafHomComplex X L' I').obj).iCycles 0)).1 inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    iCycles_globalHomCocycle, iCycles_globalHomCocycle, h]

end AlgebraicGeometry.RingedSite

end
