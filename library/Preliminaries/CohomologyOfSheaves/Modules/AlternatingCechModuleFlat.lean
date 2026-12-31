/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Regular.RegularSequence
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.Divisors.PushforwardRegularity.OpenStalkExactness
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleComplex

/-!
# Flatness of the terms of the alternating Čech complex

Let `f : X ⟶ Spec A` be a separated morphism, `F` a quasi-coherent `𝒪_X`-module flat over `A`, and
`U` a finite family of affine opens of `X`. The terms of the alternating Čech complex of `F` are
flat `A`-modules, since the alternating cochains are the ordered cochains, a finite product of
modules of sections.

## Main definitions

* `DCAG.Cech.ordLinearEquiv`: the `A`-linear equivalence of alternating and ordered cochains.

## Main results

* `DCAG.Cech.sections_flat`: the sections of `F` over an affine open are a flat `A`-module.
* `DCAG.Cech.inter_isAffineOpen`: a finite intersection of affine opens of `X` is affine.
* `DCAG.Cech.alternatingCechModuleComplex_flat`: the terms of the alternating Čech complex are flat.

## References

* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.Cech

/-! ### Sections over affine opens -/

/-- A finite product of flat modules is flat. -/
theorem flat_pi_of_finite {R : Type*} [CommRing R] {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Flat R (M i)] :
    Module.Flat R (∀ i, M i) := by
  classical
  let := Fintype.ofFinite ι
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R)).symm

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

variable {I : Type u} (U : I → X.Opens) (F : X.Modules)

/-- The sections over an affine open of a quasi-coherent module flat over `A` are a flat
`A`-module. -/
theorem sections_flat [F.IsQuasicoherent] (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (W : X.Opens) (hW : IsAffineOpen W) :
    letI := sectionsModule f F W
    Module.Flat A Γ(F, W) := by
  let := sectionsModule f F W
  let : Module Γ(Spec (CommRingCat.of A), ⊤) Γ(F, W) :=
    Module.compHom _ (f.appLE ⊤ W (by simp)).hom
  have h2 := ((isFlatOver_tfae f F).out 1 2).mp hflat
  have h : Module.Flat Γ(Spec (CommRingCat.of A), ⊤) Γ(F, W) :=
    h2 W hW ⊤ (isAffineOpen_top _) (by simp)
  let e : A ≃+* Γ(Spec (CommRingCat.of A), ⊤) :=
    (asIso (toSpecΓ (CommRingCat.of A))).commRingCatIsoToRingEquiv
  refine DCAG.RingTheory.Flat.flat_of_ringEquiv e.symm fun b x ↦ ?_
  have key : (toSpecΓ (CommRingCat.of A)).hom (e.symm b) = b := e.apply_symm_apply b
  change (f.appLE ⊤ W (by simp)).hom b • x =
    (f.appLE ⊤ W (by simp)).hom ((toSpecΓ (CommRingCat.of A)).hom (e.symm b)) • x
  rw [key]

/-- A finite intersection of affine opens of a scheme separated over an affine base is affine. -/
@[ega "IV 21.12.8" "more general"]
theorem inter_isAffineOpen [IsSeparated f] (hU : ∀ i, IsAffineOpen (U i)) {p : ℕ}
    (i : Fin (p + 1) → I) : IsAffineOpen (CechCochains.inter U i) := by
  have : IsSeparated (terminal.from X) := by
    rw [show terminal.from X = f ≫ terminal.from (Spec (CommRingCat.of A)) from
      terminal.hom_ext _ _]
    infer_instance
  exact IsAffineOpen.iInf fun k ↦ hU (i k)

/-! ### The ordered cochains as an `A`-module -/

section Ordered

variable [LinearOrder I]

/-- The ordered Čech cochains of degree `p` form an `A`-module. -/
@[instance_reducible]
def ordCochainModule (p : ℕ) : Module A (CechCochains.OrdCochain U F.presheaf p) :=
  letI : ∀ i : CechCochains.OrdIndex (I := I) p, Module A Γ(F, CechCochains.inter U i.1) :=
    fun _ ↦ sectionsModule f F _
  inferInstanceAs
    (Module A (∀ i : CechCochains.OrdIndex (I := I) p, Γ(F, CechCochains.inter U i.1)))

/-- The restriction of an alternating cochain to the strictly increasing tuples, as an `A`-linear
map. -/
def piLinear (p : ℕ) :
    letI := cochainModule f U F p
    letI := ordCochainModule f U F p
    alternatingSubmodule f U F p →ₗ[A] CechCochains.OrdCochain U F.presheaf p :=
  letI := cochainModule f U F p
  letI := ordCochainModule f U F p
  { toFun := fun s ↦ CechCochains.toOrd U F.presheaf p s.1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The restriction of alternating cochains to the strictly increasing tuples is bijective
([Stacks, Tag 01FJ]). -/
theorem piLinear_bijective (p : ℕ) : Function.Bijective (piLinear f U F p) :=
  (CechCochains.ordAddEquivAlternating U F.presheaf p).symm.bijective

/-- The alternating Čech cochains are the ordered Čech cochains, as `A`-modules
([Stacks, Tag 01FJ]). -/
def ordLinearEquiv (p : ℕ) :
    letI := cochainModule f U F p
    letI := ordCochainModule f U F p
    alternatingSubmodule f U F p ≃ₗ[A] CechCochains.OrdCochain U F.presheaf p :=
  letI := cochainModule f U F p
  letI := ordCochainModule f U F p
  LinearEquiv.ofBijective (piLinear f U F p) (piLinear_bijective f U F p)

end Ordered

/-! ### Termwise flatness -/

/-- Let `X` be separated over `A`, `F` a quasi-coherent module flat over `A` and `U` a finite family
of affine opens. Every term of the alternating Čech complex of `F` is a flat `A`-module. -/
theorem alternatingCechModuleComplex_flat [Finite I] [IsSeparated f] [F.IsQuasicoherent]
    (hU : ∀ i, IsAffineOpen (U i)) (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ) :
    Module.Flat A ((alternatingCechModuleComplex f U F).X n) := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let := cochainModule f U F n
  let : ∀ i : CechCochains.OrdIndex (I := I) n, Module A Γ(F, CechCochains.inter U i.1) :=
    fun _ ↦ sectionsModule f F _
  let := ordCochainModule f U F n
  have hsec : ∀ i : CechCochains.OrdIndex (I := I) n,
      Module.Flat A Γ(F, CechCochains.inter U i.1) :=
    fun i ↦ sections_flat f F hflat _ (inter_isAffineOpen f U hU i.1)
  have hord : Module.Flat A (CechCochains.OrdCochain U F.presheaf n) :=
    flat_pi_of_finite fun i : CechCochains.OrdIndex (I := I) n ↦ Γ(F, CechCochains.inter U i.1)
  exact Module.Flat.of_linearEquiv (ordLinearEquiv f U F n)

end DCAG.Cech

end

end
