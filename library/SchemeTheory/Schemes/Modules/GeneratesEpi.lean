/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.ShiftedRegularSumHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Schemes.Modules.GradedFiniteTypeScheme

/-!
# Generation of a graded module by sections, and epimorphisms from shifted regular modules

Finitely many homogeneous sections of degrees `e_j` of a graded module `M` over an object `U`
generate `M` over `U`, in the sense of AxiomMath's `SheafOfModules.GradedModule.Generates`, if and
only if the attached homomorphism `⨁_j A(-e_j)|_U ⟶ M|_U` is an epimorphism.  Hence a graded
module on a scheme is of finite type if and only if every point has an affine open neighborhood
on which it is a quotient of a finite direct sum of shifts of the algebra: the notion "locally
finitely generated" of [Lan26l, Notation 5.1].

## Main results

* `SheafOfModules.GradedModule.exists_generates_iff_exists_epi`: generation by sections and
  epimorphisms from `⨁_j A(-e_j)|_U`.
* `SheafOfModules.GradedModule.isFiniteType_iff_forall_exists_isAffineOpen_epi`: finite type on a
  scheme, in the form of [Lan26l, Notation 5.1].

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 5.1.

## Tags

graded module, finite type, epimorphism
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules.GradedModule

section Over

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {A : GradedAlgebra.{u, u} R} (M : GradedModule.{u, u, u} A) (U : C) {d : ℤ}

/-- Over the slice site at `U`, the component of `shiftedRegularHom` attached to a section `x`
is the action of the restriction of `x`. -/
theorem shiftedRegularHomApp_over (x : ((M.over U).piece d).sections) (k : ℤ) (W : Over U)
    (c : (A.piece (k - d)).val.obj (op W.left)) :
    shiftedRegularHomApp (M.over U) x k (op W) c =
      M.smulSection k
        ((M.piece d).val.restrictₛₗ W.hom.op (DCAG.SheafOfModules.evalOver x)) c := by
  have hx : x.eval (op W) =
      (M.piece d).val.restrictₛₗ W.hom.op (DCAG.SheafOfModules.evalOver x) :=
    (x.property (Over.homMk W.hom (Category.comp_id _) : W ⟶ Over.mk (𝟙 U)).op).symm
  exact congrArg (fun y ↦ M.smulSection k y c) hx

variable [HasSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {n : ℕ} (e : Fin n → ℤ)

/-- The homomorphism `⨁_j A(-e_j)|_U ⟶ M|_U` attached to sections `x_j` of `M` over `U` is an
epimorphism if and only if the `x_j` generate `M` over `U`. -/
theorem epi_shiftedRegularSumHom_over_iff (x : ∀ j, ((M.over U).piece (e j)).sections) :
    Epi (shiftedRegularSumHom (M.over U) x) ↔
      M.Generates e fun j ↦ DCAG.SheafOfModules.evalOver (x j) := by
  rw [epi_shiftedRegularSumHom_iff]
  constructor
  · intro h k V f z
    obtain ⟨S, hS, hSc⟩ := h k (Over.mk f) z
    refine J.superset_covering (fun W g hg ↦ ?_) ((J.mem_over_iff S).mp hS)
    obtain ⟨c, hc⟩ := hSc _ ((Sieve.overEquiv_iff S g).mp hg)
    refine ⟨c, Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc⟩
    exact (shiftedRegularHomApp_over M U (x j) k (Over.mk (g ≫ f)) (c j)).symm
  · intro h k V z
    refine ⟨(Sieve.overEquiv V).symm (M.combinationSieve e _ k V.hom z),
      J.overEquiv_symm_mem_over V _ (h k V.left V.hom z), fun W g hg ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Sieve.overEquiv_symm_iff _ g).mp hg
    refine ⟨c, Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc⟩
    rw [shiftedRegularHomApp_over M U (x j) k W (c j), Over.w g]

/-- There are sections of `M` over `U` of the degrees `e_j` which generate `M` over `U` if and only
if there is an epimorphism `⨁_j A(-e_j)|_U ⟶ M|_U`. -/
theorem exists_generates_iff_exists_epi :
    (∃ s : ∀ j, (M.piece (e j)).val.obj (op U), M.Generates e s) ↔
      ∃ φ : (⨁ fun j ↦ (regularModule (A.over U)).shift (-e j)) ⟶ M.over U, Epi φ := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨shiftedRegularSumHom (M.over U) fun j ↦ DCAG.SheafOfModules.mkOver (s j),
      (epi_shiftedRegularSumHom_over_iff M U e _).mpr ?_⟩
    have h : (fun j ↦ DCAG.SheafOfModules.evalOver
        (DCAG.SheafOfModules.mkOver (M := M.piece (e j)) (s j))) = s :=
      funext fun j ↦ DCAG.SheafOfModules.evalOver_mkOver (s j)
    rw [h]
    exact hs
  · rintro ⟨φ, hφ⟩
    have h : shiftedRegularSumHom (M.over U) (fun j ↦ sectionOfShiftedRegularHom (M.over U)
        (biproduct.ι (fun j ↦ (regularModule (A.over U)).shift (-e j)) j ≫ φ)) = φ :=
      biproduct.hom_ext' _ _ fun j ↦ (biproduct.ι_desc _ _).trans
        (shiftedRegularHom_sectionOfShiftedRegularHom _ _)
    exact ⟨_, (epi_shiftedRegularSumHom_over_iff M U e _).mp (h ▸ hφ)⟩

end Over

section Scheme

variable {X : Scheme.{u}} {A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}

/-- **Notation 5.1** (`not:graded_sym_modules`): a graded module `M` over a graded algebra `A` of
modules on a scheme is of finite type, in the sense of AxiomMath's
`SheafOfModules.GradedModule.IsFiniteType`, if and only if every point has an affine open
neighborhood `U` with an epimorphism `⨁_j A(-d_j)|_U ⟶ M|_U` of graded modules for some integers
`d_1, …, d_n`.

Source statement: "Recall that a graded
$\operatorname{Sym}_{\mathcal{O}_T}(\mathcal{V})$-module
$\mathcal{M}=\oplus_{m\in\mathbb{Z}}\mathcal{M}_m$ is \textbf{locally finitely generated} if
every point has an affine open neighborhood on which there is a surjection
$\oplus_{j=1}^r\operatorname{Sym}_{\mathcal{O}_T}(\mathcal{V})(-d_j)\to\mathcal{M}$ for some
integers $d_1,\ldots,d_r$, where
$\operatorname{Sym}_{\mathcal{O}_T}(\mathcal{V})(-d)_m
=\operatorname{Sym}_{\mathcal{O}_T}^{m-d}(\mathcal{V})$,
with negative symmetric powers understood to be zero."  The statement here is for any graded
algebra `A` in place of the symmetric algebra; `A(-d)` is `(regularModule A).shift (-d)` and the
restriction to `U` is the restriction to the slice site. -/
@[paper Lan26l "not:graded_sym_modules"]
theorem isFiniteType_iff_forall_exists_isAffineOpen_epi (M : GradedModule.{u, u, u} A) :
    M.IsFiniteType ↔ ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∃ (n : ℕ) (d : Fin n → ℤ)
        (φ : (⨁ fun j ↦ (regularModule (A.over U)).shift (-d j)) ⟶ M.over U), Epi φ := by
  rw [isFiniteType_iff_forall_exists_isAffineOpen_generates]
  refine forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun n ↦ exists_congr fun d ↦ ?_
  exact exists_generates_iff_exists_epi M U d

end Scheme

end SheafOfModules.GradedModule
