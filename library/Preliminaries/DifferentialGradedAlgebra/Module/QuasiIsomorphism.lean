/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/QuasiIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one cohomology functor on the
homotopy category; universes; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.Triangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-isomorphisms in the homotopy category of differential graded modules

Cohomology of right differential graded modules factors through the homotopy category, and `H⁰` is a
homological functor on it. The acyclic modules are those all of whose shifts are sent to zero by
this functor. They form a saturated triangulated subcategory, and the morphisms whose cone is
acyclic are the quasi-isomorphisms.

## Main definitions

* `DifferentialGradedModule.acyclic`: the acyclic modules in the homotopy category.
* `DifferentialGradedModule.quasiIsomorphisms`: the quasi-isomorphisms in the homotopy category.
* `DifferentialGradedModule.degreeZeroHomologyOnHomotopy`: the functor `H⁰` on the homotopy
  category.

## Main results

* `DifferentialGradedModule.degreeZeroHomologyOnHomotopy_isHomological`: the functor `H⁰` is
  homological.
* `DifferentialGradedModule.acyclic_trW_eq_quasiIsomorphisms`: the morphisms with acyclic cone are
  the quasi-isomorphisms.

## References

* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW)
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

section Homotopy

variable {A} {M N : DifferentialGradedModule.{u, v, w} A}

/-- A homotopy restricted to the homogeneous elements of degree `i`. -/
def Homotopy.gradedMap {f g : Hom M N} (h : Homotopy f g) (i j : ℤ) (hij : j + 1 = i) :
    M.grading i →ₗ[R] N.grading j :=
  (h.toLinearMap.restrictScalars R).restrict fun x hx ↦ by
    obtain rfl : j = i - 1 := by lia
    exact h.map_grading i x hx

/-- The maps between the terms of the cochain complexes that a homotopy defines. -/
def Homotopy.cochainHom {f g : Hom M N} (h : Homotopy f g) (i j : ℤ) :
    M.toCochainComplex.X i ⟶ N.toCochainComplex.X j :=
  if hij : j + 1 = i then ModuleCat.ofHom (h.gradedMap i j hij) else 0

/-- For `j + 1 = i`, the map from degree `i` to degree `j` is the restriction of the homotopy. -/
theorem Homotopy.cochainHom_eq {f g : Hom M N} (h : Homotopy f g) (i j : ℤ) (hij : j + 1 = i) :
    h.cochainHom i j = ModuleCat.ofHom (h.gradedMap i j hij) := dite_eq_left hij

/-- A homotopy of homomorphisms of differential graded modules is a homotopy of the maps of cochain
complexes. -/
def Homotopy.toCochainHomotopy {f g : Hom M N} (h : Homotopy f g) :
    _root_.Homotopy f.toCochainMap g.toCochainMap where
  hom := h.cochainHom
  zero i j hij := dite_eq_right fun hh ↦ hij (ComplexShape.up_mk _ _ hh)
  comm i := by
    obtain ⟨j, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by lia⟩
    rw [dNext_eq _ (ComplexShape.up_mk (j + 1) (j + 1 + 1) rfl),
      prevD_eq _ (ComplexShape.up_mk j (j + 1) rfl),
      h.cochainHom_eq (j + 1 + 1) (j + 1) rfl, h.cochainHom_eq (j + 1) j rfl, toCochainComplex_d,
        toCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x : M.grading (j + 1) ↦ Subtype.ext ?_)
    exact (sub_eq_iff_eq_add.mp (h.homotopy_eq x.1)).trans
      (congrArg (· + g.toFun x.1) (add_comm _ _))

/-- A homomorphism that is homotopic to a quasi-isomorphism is a quasi-isomorphism. -/
theorem quasiIso_of_homotopic {f g : M ⟶ N} (h : Homotopic f g) (hf : QuasiIso f.toCochainMap) :
    QuasiIso g.toCochainMap := by
  rw [quasiIso_iff] at hf ⊢
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← h.some.toCochainHomotopy.homologyMap_eq i,
    ← quasiIsoAt_iff_isIso_homologyMap]
  exact hf i

end Homotopy

section Shift

/-- The cochain complex of the shift of a differential graded module is the shift of its cochain
complex. -/
noncomputable def shiftCompForgetToCochainComplexIso (n : ℤ) :
    shiftFunctor A n ⋙ forgetToCochainComplex.{u, v, w} A ≅
      forgetToCochainComplex.{u, v, w} A ⋙ CategoryTheory.shiftFunctor
        (CochainComplex (ModuleCat.{w} R) ℤ) n :=
  NatIso.ofComponents (fun M ↦ HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (Iso.refl (ModuleCat.of R (M.grading (i + n)))))
    (by
      rintro i _ rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun x : M.grading (i + n) ↦ Subtype.ext ?_)
      have h₁ := toCochainComplex_d_apply M (show i + n + 1 = i + 1 + n by lia) x
      have h₂ := toCochainComplex_d_apply (shift M n) (n := i) rfl x
      exact (congrArg (n.negOnePow • ·) h₁).trans h₂.symm)) (by
    intro M N f
    ext i x
    rfl)

end Shift

section Cohomology

/-- The functor `H⁰` on the homotopy category of differential graded modules. -/
@[stacks 09KW "factorization of degree-zero cohomology"]
noncomputable def degreeZeroHomologyOnHomotopy : HomotopyCategory.{u, v, w} A ⥤ ModuleCat.{w} R :=
  CategoryTheory.Quotient.lift (homotopyRel.{u, v, w} A)
    (forgetToCochainComplex.{u, v, w} A ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{w} R)
      (ComplexShape.up ℤ) 0)
    fun _ _ _ _ h ↦ h.some.toCochainHomotopy.homologyMap_eq 0

/-- The functor `H⁰` on the homotopy category gives the cohomology in degree zero of a module. -/
noncomputable def degreeZeroHomologyOnHomotopyIso :
    toHomotopyCategory.{u, v, w} A ⋙ degreeZeroHomologyOnHomotopy A ≅
      forgetToCochainComplex.{u, v, w} A ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- The cohomology in degree `i` of a module is `H⁰` of its shift by `i`. -/
noncomputable def shiftCompDegreeZeroHomologyIso (i : ℤ) :
    toHomotopyCategory.{u, v, w} A ⋙ CategoryTheory.shiftFunctor (HomotopyCategory.{u, v, w} A) i ⋙
        degreeZeroHomologyOnHomotopy A ≅
      forgetToCochainComplex.{u, v, w} A ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℤ) i :=
  Functor.isoWhiskerRight ((toHomotopyCategory.{u, v, w} A).commShiftIso i).symm
    (degreeZeroHomologyOnHomotopy A) ≪≫
    Functor.isoWhiskerLeft (shiftFunctor A i) (degreeZeroHomologyOnHomotopyIso A) ≪≫
    Functor.isoWhiskerRight (shiftCompForgetToCochainComplexIso A i)
      (HomologicalComplex.homologyFunctor _ _ 0) ≪≫
    Functor.isoWhiskerLeft (forgetToCochainComplex.{u, v, w} A)
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso i 0 i (add_zero i))

/-- A homomorphism induces an isomorphism on `H⁰` of the shifts by `i` exactly when it does on the
cohomology in degree `i`. -/
theorem isIso_degreeZeroHomologyOnHomotopy_map_shift_iff
    {M N : DifferentialGradedModule.{u, v, w} A}
    (g : M ⟶ N) (i : ℤ) :
    IsIso ((degreeZeroHomologyOnHomotopy A).map (((toHomotopyCategory.{u, v, w} A).map g)⟦i⟧')) ↔
      IsIso (HomologicalComplex.homologyMap ((forgetToCochainComplex.{u, v, w} A).map g) i) :=
  NatIso.isIso_map_iff (shiftCompDegreeZeroHomologyIso A i) g

/-- The functor `H⁰` on the homotopy category is additive. -/
instance degreeZeroHomologyOnHomotopy_additive :
    (degreeZeroHomologyOnHomotopy.{u, v, w} A).Additive :=
  have := Functor.additive_of_iso (degreeZeroHomologyOnHomotopyIso.{u, v, w} A).symm
  Functor.additive_of_full_essSurj_comp (toHomotopyCategory.{u, v, w} A) _

variable {A} in
/-- An admissible short exact sequence gives a short exact sequence of cochain complexes. -/
theorem CompatibleSplittings.shortExact {K L M : DifferentialGradedModule.{u, v, w} A} {f : K ⟶ L}
    {g : L ⟶ M}
    (c : CompatibleSplittings f g) :
    ((ShortComplex.mk f g (Hom.ext (LinearMap.ext c.g_f))).map
      (forgetToCochainComplex.{u, v, w} A)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    refine fun y : L.grading n ↦
      ⟨fun hy ↦ ⟨⟨c.π.toFun y.1, c.π.map_grading n _ y.2⟩, Subtype.ext ?_⟩, ?_⟩
    · have h := c.decomposition y.1
      rwa [show g.toFun y.1 = 0 from congrArg Subtype.val hy, map_zero, add_zero] at h
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (c.g_f (x : K.grading n).1)
  · rw [ModuleCat.mono_iff_injective]
    exact fun _ _ h ↦ Subtype.ext (c.isAdmissibleShortExact.injective (congrArg Subtype.val h))
  · rw [ModuleCat.epi_iff_surjective]
    exact fun y : M.grading n ↦ ⟨⟨c.s.toFun y.1, c.s.map_grading n _ y.2⟩, Subtype.ext (c.g_s y.1)⟩

/-- The functor `H⁰` on the homotopy category is homological. -/
instance degreeZeroHomologyOnHomotopy_isHomological :
    (degreeZeroHomologyOnHomotopy.{u, v, w} A).IsHomological := by
  refine Functor.IsHomological.mk' _ fun T hT ↦ ?_
  obtain ⟨K, L, M, f, g, c, ⟨e⟩⟩ := (isDistinguishedTriangle_iff T).mp hT
  refine ⟨associatedTriangleOfSplittings c, e, ?_⟩
  exact (ShortComplex.exact_iff_of_iso
    ((ShortComplex.mk f g (Hom.ext (LinearMap.ext c.g_f))).mapNatIso
    (degreeZeroHomologyOnHomotopyIso A))).mpr (c.shortExact.homology_exact₂ 0)

end Cohomology

section Acyclic

/-- The acyclic differential graded modules in the homotopy category. -/
@[stacks 09KW "acyclic subcategory"]
def acyclic : ObjectProperty (HomotopyCategory.{u, v, w} A) :=
  fun X ↦ X.as.toCochainComplex.Acyclic

/-- The quasi-isomorphisms in the homotopy category of differential graded modules. -/
@[stacks 09KW "quasi-isomorphisms"]
def quasiIsomorphisms : MorphismProperty (HomotopyCategory.{u, v, w} A) :=
  fun X Y f ↦ ∀ g : X.as ⟶ Y.as, (toHomotopyCategory.{u, v, w} A).map g = f →
    QuasiIso ((forgetToCochainComplex A).map g)

/-- The class of a homomorphism is a quasi-isomorphism exactly when the map of cochain complexes is
one. -/
@[stacks 09KW "quasi-isomorphisms represented by DG-module maps"]
theorem quasiIsomorphisms_map_iff {M N : DifferentialGradedModule.{u, v, w} A} (g : M ⟶ N) :
    quasiIsomorphisms A ((toHomotopyCategory.{u, v, w} A).map g) ↔
      QuasiIso ((forgetToCochainComplex A).map g) :=
  ⟨fun h ↦ h g rfl, fun hg _ hg' ↦
    quasiIso_of_homotopic ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp hg'.symm) hg⟩

/-- The acyclic modules are the homological kernel of `H⁰`: the modules all of whose shifts have
zero `H⁰`. -/
theorem homologicalKernel_degreeZeroHomology_eq_acyclic :
    (degreeZeroHomologyOnHomotopy.{u, v, w} A).homologicalKernel = acyclic A := by
  ext X
  refine Iff.trans ?_ (HomologicalComplex.acyclic_iff _).symm
  exact forall_congr' fun i ↦ ((shiftCompDegreeZeroHomologyIso A i).app X.as).isZero_iff.trans
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).symm

/-- The acyclic modules are closed under isomorphisms in the homotopy category. -/
@[stacks 09KW "strict fullness"]
instance acyclic_isClosedUnderIsomorphisms : (acyclic.{u, v, w} A).IsClosedUnderIsomorphisms := by
  rw [← homologicalKernel_degreeZeroHomology_eq_acyclic]
  infer_instance

/-- The acyclic modules form a triangulated subcategory of the homotopy category. -/
@[stacks 09KW "triangulated subcategory"]
instance acyclic_isTriangulated : (acyclic.{u, v, w} A).IsTriangulated := by
  rw [← homologicalKernel_degreeZeroHomology_eq_acyclic]
  infer_instance

/-- The triangulated subcategory of acyclic modules is saturated. -/
@[stacks 09KW "saturation of acyclic modules"]
instance acyclic_isSaturated : (acyclic.{u, v, w} A).IsSaturated := by
  rw [← homologicalKernel_degreeZeroHomology_eq_acyclic]
  exact (Functor.isTriangulated_and_isSaturated_homologicalKernel _).2

/-- The morphisms of the homotopy category whose cone is acyclic are the quasi-isomorphisms. -/
@[stacks 09KW "associated multiplicative system"]
theorem acyclic_trW_eq_quasiIsomorphisms : (acyclic.{u, v, w} A).trW = quasiIsomorphisms A := by
  let H := degreeZeroHomologyOnHomotopy.{u, v, w} A
  let _ : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  ext X Y f
  obtain ⟨g, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := X.as) (Y := Y.as) f
  rw [← homologicalKernel_degreeZeroHomology_eq_acyclic]
  refine (H.mem_homologicalKernel_trW_iff _).trans
    (Iff.trans ?_ (quasiIsomorphisms_map_iff A g).symm)
  rw [quasiIso_iff]
  exact forall_congr' fun i ↦ (isIso_degreeZeroHomologyOnHomotopy_map_shift_iff A g i).trans
    (quasiIsoAt_iff_isIso_homologyMap _ i).symm

/-- The quasi-isomorphisms are stable under composition with isomorphisms. -/
instance quasiIsomorphisms_respectsIso : (quasiIsomorphisms.{u, v, w} A).RespectsIso := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  infer_instance

/-- The quasi-isomorphisms have a left calculus of fractions. -/
instance quasiIsomorphisms_hasLeftCalculusOfFractions :
    (quasiIsomorphisms.{u, v, w} A).HasLeftCalculusOfFractions := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  infer_instance

/-- The quasi-isomorphisms have a right calculus of fractions. -/
instance quasiIsomorphisms_hasRightCalculusOfFractions :
    (quasiIsomorphisms.{u, v, w} A).HasRightCalculusOfFractions := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  infer_instance

/-- The quasi-isomorphisms are compatible with the triangulation of the homotopy category. -/
instance quasiIsomorphisms_isCompatibleWithTriangulation :
    (quasiIsomorphisms.{u, v, w} A).IsCompatibleWithTriangulation := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  infer_instance

/-- The quasi-isomorphisms form a saturated multiplicative system. -/
@[stacks 09KW "saturated multiplicative system"]
theorem quasiIsomorphisms_isSaturated : (quasiIsomorphisms.{u, v, w} A).IsSaturated := by
  rw [← acyclic_trW_eq_quasiIsomorphisms, ← homologicalKernel_degreeZeroHomology_eq_acyclic]
  exact (Functor.isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift
    (degreeZeroHomologyOnHomotopy A)
    (degreeZeroHomologyOnHomotopy A).homologicalKernel.trW.Q).2.1.1

end Acyclic

end DifferentialGradedModule
