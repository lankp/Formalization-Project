/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/InjectiveQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Preliminaries.CohomologyOfSheaves.Cech.DegreeZeroAndTheSheafCondition
public import Preliminaries.CohomologyOfSheaves.Cech.TotalComplexRefinement
public import Preliminaries.CohomologyOfSheaves.CechDegreeZero.Augmentation
public import Preliminaries.CohomologyOfSheaves.RecoveryA.GlobalSectionsToCech
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# The Čech complex of a complex of injectives

Let `(X, O_X)` be a ringed space and `U` an open cover of `X`. This file proves the lemmas for the
quasi-isomorphism `Γ(X, K) ⟶ Tot(Č(U, K))` for a bounded below complex `K` of injective modules. It
holds because the rows of the Čech double complex are resolutions of the terms of `Γ(X, K)`
([Stacks, Tag 0133]).

## Main definitions

* `DCAG.Cech.underlyingPresheafComplexFunctor`: the complex of abelian presheaves underlying a
  complex of modules.

## Main results

* `DCAG.Cech.isIso_globalSectionsCechRestriction_kernelLift`: the global sections of a sheaf of
  modules are the kernel of the first Čech differential.
* `DCAG.Cech.isIso_extendZero_kernelLift`: the same for a complex extended by zero to the degrees in
  `ℤ`.
* `DCAG.Cech.quasiIso_of_componentwise_resolution_map`: a map to a total complex given by an
  augmentation of its rows is a quasi-isomorphism.

## References

* [Stacks Project, Tag 08BN](https://stacks.math.columbia.edu/tag/08BN)
* [Stacks Project, Tag 07M9](https://stacks.math.columbia.edu/tag/07M9)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01EG](https://stacks.math.columbia.edu/tag/01EG)
* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace Opposite

universe u v

namespace DCAG.Cech

variable (X : TopCat.{u})

/-- The complex of abelian presheaves underlying a complex of sheaves of modules. It is reducible
since it only abbreviates a functor. -/
noncomputable abbrev underlyingPresheafComplexFunctor
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).mapHomologicalComplex (up ℤ)

/-- The Čech complex with degrees in `ℤ` preserves zero morphisms. -/
instance cechComplexFunctorInt_preservesZeroMorphisms
    {C : Type u} [Category.{v} C] [HasFiniteProducts C] {κ : Type u} (U : κ → C)
    [(CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{u}) U).PreservesZeroMorphisms] :
    (cechComplexFunctorInt U).PreservesZeroMorphisms := by
  constructor
  intro A B
  change (embeddingUpNat.extendFunctor AddCommGrpCat.{u}).map
    ((CategoryTheory.cechComplexFunctor U).map 0) = 0
  rw [Functor.map_zero, Functor.map_zero]

/-- The components of the restriction of a global section to the Čech cochains are its restrictions
to the intersections. -/
private lemma globalSectionsCechRestriction_π
    {κ : Type u} (U : κ → Opens X) (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (i : Fin (n + 1) → κ) :
    globalSectionsCechRestriction X U P n ≫
        Pi.π (fun j : Fin (n + 1) → κ ↦ P.obj (op (∏ᶜ fun a ↦ U (j a)))) i =
      P.map (homOfLE (le_top (a := ∏ᶜ fun a ↦ U (i a)))).op :=
  Pi.lift_comp_π _ i

/-- The restriction of a global section to the Čech cochains of degree zero is
`cechDegreeZeroRestriction`. -/
private lemma globalSectionsCechRestriction_eq_cechDegreeZeroRestriction
    {κ : Type u} (U : κ → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    globalSectionsCechRestriction X U P 0 =
      DCAG.Cohomology.CechDegreeZero.cechDegreeZeroRestriction P ⊤ U hU := by
  refine Pi.hom_ext (f := fun i : Fin 1 → κ ↦ P.obj (op (∏ᶜ fun a ↦ U (i a)))) _ _ fun i ↦ ?_
  have hthin : P.map (eqToHom (congrArg op hU)) ≫
        P.map (Quiver.Hom.op
          (Pi.π (fun a : Fin 1 ↦ U (i a)) 0 ≫ homOfLE (le_iSup U (i 0)))) =
      P.map (homOfLE (le_top (a := ∏ᶜ fun a ↦ U (i a)))).op :=
    (P.map_comp _ _).symm.trans (congrArg P.map (Subsingleton.elim _ _))
  exact (globalSectionsCechRestriction_π X U P 0 i).trans
    (hthin.symm.trans
      (DCAG.Cohomology.CechDegreeZero.cechDegreeZeroRestriction_π P ⊤ U hU i).symm)

/-- If the map `r : A ⟶ C⁰` with `r ≫ d = 0` induces an isomorphism of `A` with `H⁰(C)`, then it
induces an isomorphism with the kernel of the first differential. -/
private theorem isIso_kernelLift_of_homologyZeroIso
    {A : AddCommGrpCat.{u}} (C : CochainComplex AddCommGrpCat.{u} ℕ)
    (r : A ⟶ C.X 0) (hr : r ≫ C.d 0 1 = 0)
    (f : A ⟶ C.homology 0) [IsIso f]
    (hf : f ≫ C.homologyι 0 = r ≫ C.pOpcycles 0) :
    IsIso (kernel.lift (C.d 0 1) r hr) := by
  let s : A ⟶ C.cycles 0 := f ≫ C.isoHomologyπ₀.inv
  have harrow : (C.isoHomologyπ₀.inv ≫ C.iCycles 0) ≫ C.pOpcycles 0 =
      C.homologyι 0 := by
    rw [← cancel_epi (C.homologyπ 0)]
    simp only [Category.assoc, C.homology_π_ι]
    simp
  have hs : s ≫ C.iCycles 0 = r := by
    apply (cancel_mono (C.pOpcycles 0)).mp
    dsimp [s]
    simpa only [Category.assoc, harrow] using hf
  have hlim : IsLimit (KernelFork.ofι r hr) :=
    IsKernel.isoKernel (C.d 0 1) r
      (C.cyclesIsKernel (i := 0) (j := 1) (by simp))
      (asIso s) hs
  let e := hlim.conePointUniqueUpToIso (kernelIsKernel (C.d 0 1))
  have he : e.hom = kernel.lift (C.d 0 1) r hr := by
    apply (cancel_mono (kernel.ι (C.d 0 1))).mp
    simpa only [KernelFork.ι_ofι, Fork.ι_ofι, Fork.app_zero_eq_ι, kernel.lift_ι] using
      hlim.conePointUniqueUpToIso_hom_comp
        (kernelIsKernel (C.d 0 1)) WalkingParallelPair.zero
  rw [← he]
  infer_instance

/-- The global sections of a sheaf of modules are the kernel of the first Čech differential. -/
theorem isIso_globalSectionsCechRestriction_kernelLift
    {κ : Type u} (U : κ → Opens X) (hU : (⊤ : Opens X) = iSup U)
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (M : SheafOfModules.{u} S) :
    IsIso (kernel.lift
      (((cechComplexFunctor U).obj
        ((SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj).obj M)).d 0 1)
      (globalSectionsCechRestriction X U
        ((SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj).obj M) 0)
      (globalSectionsCechRestriction_d X U
        ((SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj).obj M))) := by
  let P := (SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj).obj M
  let C := (cechComplexFunctor U).obj P
  have hP : TopCat.Presheaf.IsSheaf P := M.isSheaf
  obtain ⟨f, ⟨hf, hcomp⟩, _⟩ :=
    ((DCAG.Cohomology.CechDegreeZero.isSheaf_iff_existsUnique_cechRestrictionHomologyMap
      P).mp hP) κ ⊤ U hU
  have : IsIso f := hf
  apply isIso_kernelLift_of_homologyZeroIso C
    (globalSectionsCechRestriction X U P 0)
    (globalSectionsCechRestriction_d X U P) f
  simpa only [globalSectionsCechRestriction_eq_cechDegreeZeroRestriction X U hU P] using hcomp

/-- If `A` is the kernel of the first differential of a complex, then it is so for the complex
extended by zero to the degrees in `ℤ`. -/
theorem isIso_extendZero_kernelLift
    {A : AddCommGrpCat.{u}} (C : CochainComplex AddCommGrpCat.{u} ℕ)
    (r : A ⟶ C.X 0) (hr : r ≫ C.d 0 1 = 0)
    [IsIso (kernel.lift (C.d 0 1) r hr)]
    (hr' : (r ≫ (C.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl).inv) ≫
      (C.extend embeddingUpNat).d 0 1 = 0) :
    IsIso (kernel.lift ((C.extend embeddingUpNat).d 0 1)
      (r ≫ (C.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl).inv) hr') := by
  let e₀ := C.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl
  let e₁ := C.extendXIso embeddingUpNat (i := 1) (i' := 1) rfl
  have hw : C.d 0 1 ≫ e₁.inv = e₀.inv ≫ (C.extend embeddingUpNat).d 0 1 := by
    have hd := C.extend_d_eq embeddingUpNat (i := 0) (j := 1) rfl rfl
    change (C.extend embeddingUpNat).d 0 1 = e₀.hom ≫ C.d 0 1 ≫ e₁.inv at hd
    rw [hd]
    simp
  let k := kernel.map (C.d 0 1) ((C.extend embeddingUpNat).d 0 1)
    e₀.inv e₁.inv hw
  have hk : IsIso k := by
    dsimp [k]
    infer_instance
  have he : kernel.lift (C.d 0 1) r hr ≫ k =
      kernel.lift ((C.extend embeddingUpNat).d 0 1) (r ≫ e₀.inv) hr' := by
    apply (cancel_mono (kernel.ι ((C.extend embeddingUpNat).d 0 1))).mp
    simp [k]
  rw [← he]
  infer_instance

/-- A map from a complex `K` to the total complex of a double complex is a quasi-isomorphism if it
is given by an augmentation under which the rows are resolutions of the terms of `K`: the double
complex has finitely many nonzero terms on each antidiagonal, the rows are exact in nonzero degrees
and vanish in negative ones, and `K` is the kernel of their first differential ([Stacks, Tag 0133]).
-/
theorem quasiIso_of_componentwise_resolution_map
    {A : Type u} [Category A] [Abelian A]
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (up ℤ) (up ℤ))
    [DA.HasTotal (up ℤ)]
    (α : K ⟶ HomologicalComplex₂.rowZero DA.flip)
    (h : HomologicalComplex₂.IsColumnResolution K DA.flip α)
    (f : K ⟶ DA.total (up ℤ))
    (hf : ∀ n : ℤ, f.f n = α.f n ≫ DA.ιTotal (up ℤ) 0 n n (by simp)) :
    QuasiIso f := by
  obtain ⟨_, g, hg, hq⟩ := HomologicalComplex₂.quasiIso_total_of_resolution_flip K DA α h
  have hfg : f = g := by
    ext n
    exact (hf n).trans (hg n).symm
  rw [hfg]
  exact hq

end DCAG.Cech
