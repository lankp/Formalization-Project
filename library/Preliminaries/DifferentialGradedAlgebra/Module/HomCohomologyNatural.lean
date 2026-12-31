/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HomCohomologyNatural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.HomCohomology
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of cocycles modulo boundaries

A homomorphism of differential graded modules induces maps on the cocycles of degree `n` and on the
quotient by the boundaries. The isomorphism of this quotient with the homology of the underlying
complex is natural.

## Main definitions

* `DifferentialGradedModule.gradedCocyclesMap`: the map on cocycles
* `DifferentialGradedModule.gradedCohomologyMap`: the map on cohomology

## Main results

* `DifferentialGradedModule.gradedCohomologyIso_naturality`: the isomorphism with the homology is
  natural

## References

* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW)
* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}
  {X Y : DifferentialGradedModule A}

/-- A homomorphism of differential graded modules commutes with the differential, degreewise. -/
theorem gradedMap_gradedDifferential (g : X ⟶ Y) (n : ℤ) (x : X.grading n) :
    Y.gradedDifferential n (g.gradedMap n x) = g.gradedMap (n + 1) (X.gradedDifferential n x) :=
  Subtype.ext (LinearMap.congr_fun g.map_d (x : X.M)).symm

/-- A homomorphism of differential graded modules takes degree-`n` cocycles to degree-`n`
cocycles. -/
def gradedCocyclesMap (g : X ⟶ Y) (n : ℤ) :
    X.gradedCocycles n →ₗ[R] Y.gradedCocycles n :=
  ((g.gradedMap n).comp (X.gradedCocycles n).subtype).codRestrict _ fun c ↦ by
    rw [mem_gradedCocycles, LinearMap.comp_apply, Submodule.coe_subtype,
      gradedMap_gradedDifferential]
    simpa using congrArg (g.gradedMap (n + 1)) (mem_gradedCocycles.1 c.2)

/-- The map induced on cocycles is the degreewise map. -/
@[simp] theorem gradedCocyclesMap_val (g : X ⟶ Y) (n : ℤ) (c : X.gradedCocycles n) :
    (gradedCocyclesMap g n c : Y.grading n) = g.gradedMap n (c : X.grading n) := rfl

/-- The map induced on cocycles is compatible with the differential into the cocycles. -/
theorem gradedCocyclesMap_gradedToCocycles (g : X ⟶ Y) {i n : ℤ} (h : i + 1 = n) :
    (gradedCocyclesMap g n).comp (X.gradedToCocycles h) =
      (Y.gradedToCocycles h).comp (g.gradedMap i) := by
  subst h
  refine LinearMap.ext fun x ↦ Subtype.ext (Subtype.ext ?_)
  exact LinearMap.congr_fun g.map_d (x : X.M)

/-- The map induced on cocycles takes coboundaries to coboundaries. -/
theorem gradedCoboundaries_le_comap (g : X ⟶ Y) (n : ℤ) :
    X.gradedCoboundaries n ≤ (Y.gradedCoboundaries n).comap (gradedCocyclesMap g n) := by
  rintro c ⟨x, rfl⟩
  exact ⟨g.gradedMap (n - 1) x,
    (LinearMap.congr_fun (gradedCocyclesMap_gradedToCocycles g (show n - 1 + 1 = n by lia))
      x).symm⟩

/-- The map induced on the explicit degree-`n` cohomology by a homomorphism of differential graded
modules. -/
def gradedCohomologyMap (g : X ⟶ Y) (n : ℤ) :
    (X.gradedCocycles n ⧸ X.gradedCoboundaries n) →ₗ[R]
      (Y.gradedCocycles n ⧸ Y.gradedCoboundaries n) :=
  Submodule.mapQ _ _ (gradedCocyclesMap g n) (gradedCoboundaries_le_comap g n)

/-- The induced map on cohomology takes the class of a cocycle to the class of its image. -/
@[simp] theorem gradedCohomologyMap_mk (g : X ⟶ Y) (n : ℤ) (c : X.gradedCocycles n) :
    gradedCohomologyMap g n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (gradedCocyclesMap g n c) := rfl

/-- The comparison of three consecutive terms of the underlying cochain complex with the explicit
short complex is the identity in the middle degree. -/
theorem gradedScIso_inv_τ₂ (X : DifferentialGradedModule A) {i n : ℤ} (h : i + 1 = n) :
    (X.gradedScIso h).inv.τ₂ = 𝟙 _ := by
  subst h; rfl

/-- The inclusion of the explicit left homology datum of the degree-`n` part of the underlying
cochain complex is the inclusion of the degree-`n` cocycles. -/
theorem gradedLeftHomologyData_i (X : DifferentialGradedModule A) (n : ℤ) :
    (X.gradedLeftHomologyData n).i = ModuleCat.ofHom (X.gradedCocycles n).subtype :=
  (congrArg
      (fun t ↦ (X.gradedSc (show n - 1 + 1 = n by lia)).moduleCatLeftHomologyData.i ≫ t)
      (gradedScIso_inv_τ₂ X (show n - 1 + 1 = n by lia))).trans (Category.comp_id _)

/-- The isomorphism between the cycles of the underlying complex and the cocycles is compatible with
the inclusions into `X^n`. -/
theorem gradedCyclesIso_hom_subtype (X : DifferentialGradedModule A) (n : ℤ) :
    (X.gradedCyclesIso n).hom ≫ ModuleCat.ofHom (X.gradedCocycles n).subtype =
      ((forgetToCochainComplex A).obj X).iCycles n := by
  have h1 := (X.gradedLeftHomologyData n).cyclesIso_hom_comp_i
  have h2 := ((forgetToCochainComplex A).obj X).cyclesIsoSc'_hom_iCycles (n - 1) n (n + 1)
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
  have key : (X.gradedCyclesIso n).hom ≫ (X.gradedLeftHomologyData n).i =
      ((forgetToCochainComplex A).obj X).iCycles n :=
    (Category.assoc _ _ _).trans ((congrArg (fun t ↦ _ ≫ t) h1).trans h2)
  exact (congrArg (fun t ↦ (X.gradedCyclesIso n).hom ≫ t)
    (gradedLeftHomologyData_i X n).symm).trans key

/-- The map on cocycles is compatible with the inclusions into `X^n` and `Y^n`. -/
theorem ofHom_gradedCocyclesMap_comp_subtype (g : X ⟶ Y) (n : ℤ) :
    ModuleCat.ofHom (gradedCocyclesMap g n) ≫
        ModuleCat.ofHom (Y.gradedCocycles n).subtype =
      ModuleCat.ofHom (X.gradedCocycles n).subtype ≫
        ((forgetToCochainComplex A).map g).f n := rfl

/-- The isomorphism between the cycles of the underlying complex and the cocycles is natural. -/
theorem gradedCyclesIso_naturality (g : X ⟶ Y) (n : ℤ) :
    HomologicalComplex.cyclesMap ((forgetToCochainComplex A).map g) n ≫
        (Y.gradedCyclesIso n).hom =
      (X.gradedCyclesIso n).hom ≫ ModuleCat.ofHom (gradedCocyclesMap g n) := by
  have hmono : CategoryTheory.Mono (ModuleCat.ofHom (Y.gradedCocycles n).subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Y.gradedCocycles n).injective_subtype
  refine (cancel_mono (ModuleCat.ofHom (Y.gradedCocycles n).subtype)).1 ?_
  rw [Category.assoc, Category.assoc, ofHom_gradedCocyclesMap_comp_subtype,
    gradedCyclesIso_hom_subtype]
  exact (HomologicalComplex.cyclesMap_i _ _).trans
    ((congrArg (· ≫ ((forgetToCochainComplex A).map g).f n)
      (gradedCyclesIso_hom_subtype X n).symm).trans (Category.assoc _ _ _))

/-- The induced map on cocycles is compatible with the two quotient maps onto the explicit
cohomology. -/
theorem ofHom_gradedCocyclesMap_comp_mkQ (g : X ⟶ Y) (n : ℤ) :
    ModuleCat.ofHom (gradedCocyclesMap g n) ≫
        ModuleCat.ofHom (Y.gradedCoboundaries n).mkQ =
      ModuleCat.ofHom (X.gradedCoboundaries n).mkQ ≫
        ModuleCat.ofHom (gradedCohomologyMap g n) := rfl

/-- The isomorphism between the homology of the underlying complex and the cocycles modulo
boundaries is natural. -/
theorem gradedCohomologyIso_naturality (g : X ⟶ Y) (n : ℤ) :
    HomologicalComplex.homologyMap ((forgetToCochainComplex A).map g) n ≫
        (Y.gradedCohomologyIso n).hom =
      (X.gradedCohomologyIso n).hom ≫ ModuleCat.ofHom (gradedCohomologyMap g n) := by
  refine (cancel_epi (((forgetToCochainComplex A).obj X).homologyπ n)).1 ?_
  have e1 : ((forgetToCochainComplex A).obj X).homologyπ n ≫
        (HomologicalComplex.homologyMap ((forgetToCochainComplex A).map g) n ≫
          (Y.gradedCohomologyIso n).hom) =
      (HomologicalComplex.cyclesMap ((forgetToCochainComplex A).map g) n ≫
        (Y.gradedCyclesIso n).hom) ≫ ModuleCat.ofHom (Y.gradedCoboundaries n).mkQ := by
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]
    exact (congrArg _ (homologyπ_gradedCohomologyIso_hom Y n)).trans (Category.assoc _ _ _).symm
  have e2 : ((forgetToCochainComplex A).obj X).homologyπ n ≫
        ((X.gradedCohomologyIso n).hom ≫ ModuleCat.ofHom (gradedCohomologyMap g n)) =
      ((X.gradedCyclesIso n).hom ≫ ModuleCat.ofHom (gradedCocyclesMap g n)) ≫
        ModuleCat.ofHom (Y.gradedCoboundaries n).mkQ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t ↦ t ≫ ModuleCat.ofHom (gradedCohomologyMap g n))
      (homologyπ_gradedCohomologyIso_hom X n)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t ↦ (X.gradedCyclesIso n).hom ≫ t)
      (ofHom_gradedCocyclesMap_comp_mkQ g n).symm).trans ?_
    exact (Category.assoc _ _ _).symm
  refine e1.trans (e2.trans ?_).symm
  exact congrArg (fun t ↦ t ≫ ModuleCat.ofHom (Y.gradedCoboundaries n).mkQ)
    (gradedCyclesIso_naturality g n).symm

/-- The degree-`n` cohomology of a right differential graded `A`-module, as a functor to
`R`-modules computed by the explicit quotient of cocycles by coboundaries. -/
def gradedCohomologyFunctor (A : DifferentialGradedAlgebra R) (n : ℤ) :
    DifferentialGradedModule A ⥤ ModuleCat.{u} R where
  obj X := X.gradedCohomology n
  map g := ModuleCat.ofHom (gradedCohomologyMap g n)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    induction z using Submodule.Quotient.induction_on with
    | H c => exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext rfl))
  map_comp g h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    induction z using Submodule.Quotient.induction_on with
    | H c => exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext rfl))

/-- The natural isomorphism between the cocycles modulo boundaries and the homology of the
underlying complex. -/
def gradedCohomologyFunctorIso (A : DifferentialGradedAlgebra R) (n : ℤ) :
    forgetToCochainComplex A ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n ≅
      gradedCohomologyFunctor A n :=
  NatIso.ofComponents (fun X ↦ X.gradedCohomologyIso n)
    fun g ↦ gradedCohomologyIso_naturality g n

end DifferentialGradedModule

end
