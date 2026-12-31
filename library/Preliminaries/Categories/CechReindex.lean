/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/CechReindex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.SitesAndSheaves.CechComplex

/-!
# The Čech complex and a change of the index type

For a family `U : ι → C` and an equivalence `e : ι' ≃ ι`, the Čech complexes of `U` and of
`fun i ↦ U (e i)` are isomorphic, and so have the same cohomology. The index types may lie in
different universes. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' v v' u u'

namespace DCAG.CategoryTheory.CechReindex

open DCAG.CategoryTheory.CechComplex

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  [HasFiniteProducts C] [Preadditive A] {ι : Type w} {ι' : Type w'}

/-! ### Transporting a projection along an equality of tuples -/

variable [HasProducts.{w} A] (U : ι → C) (P : Cᵒᵖ ⥤ A)

/-- The projections to the factors at two equal tuples agree, up to the isomorphism that the
equality induces. -/
theorem pi_congr {n : ℕ} {x y : Fin (n + 1) → ι} (h : x = y) :
    π U P n x ≫ eqToHom (congrArg (fun z ↦ P.obj (op (inter U z))) h) = π U P n y := by
  subst h
  simp

/-! ### The comparison maps -/

variable [HasProducts.{w'} A] (e : ι' ≃ ι)

/-- The map in degree `n` from the Čech complex of `U` to that of the reindexed family. Its
component at `x : Fin (n + 1) → ι'` is the projection to the factor at `fun a ↦ e (x a)`. -/
noncomputable def fwd (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n ⟶
      ((cechComplexFunctor (fun i ↦ U (e i))).obj P).X n :=
  lift (fun i ↦ U (e i)) P fun x ↦ π U P n fun a ↦ e (x a)

/-- The component of `fwd` at the tuple `x` is the projection of the Čech complex of `U` at the
reindexed tuple `fun a ↦ e (x a)`. -/
@[reassoc]
theorem fwd_comp_π (n : ℕ) (x : Fin (n + 1) → ι') :
    fwd U P e n ≫ π (fun i ↦ U (e i)) P n x = π U P n (fun a ↦ e (x a)) :=
  lift_comp_π _ P _ x

/-- The map in degree `n` from the Čech complex of the reindexed family to that of `U`. Its
component at `y : Fin (n + 1) → ι` is the projection to the factor at `fun a ↦ e.symm (y a)`. -/
noncomputable def bwd (n : ℕ) :
    ((cechComplexFunctor (fun i ↦ U (e i))).obj P).X n ⟶
      ((cechComplexFunctor U).obj P).X n :=
  lift U P fun y ↦
    π (fun i ↦ U (e i)) P n (fun a ↦ e.symm (y a)) ≫
      eqToHom (congrArg (fun z ↦ P.obj (op (inter U z)))
        (funext fun a ↦ e.apply_symm_apply (y a)))

/-- The component of `bwd` at the tuple `y` is the projection of the reindexed Čech complex at
`fun a ↦ e.symm (y a)`, followed by the transport along `(fun a ↦ e (e.symm (y a))) = y`. -/
@[reassoc]
theorem bwd_comp_π (n : ℕ) (y : Fin (n + 1) → ι) :
    bwd U P e n ≫ π U P n y =
      π (fun i ↦ U (e i)) P n (fun a ↦ e.symm (y a)) ≫
        eqToHom (congrArg (fun z ↦ P.obj (op (inter U z)))
          (funext fun a ↦ e.apply_symm_apply (y a))) :=
  lift_comp_π U P _ y

/-- The two comparison maps compose to the identity on the Čech complex of `U`. -/
theorem fwd_comp_bwd (n : ℕ) : fwd U P e n ≫ bwd U P e n = 𝟙 _ :=
  hom_ext U P fun y ↦ by
    rw [Category.id_comp, Category.assoc, bwd_comp_π, fwd_comp_π_assoc]
    exact pi_congr U P (funext fun a ↦ e.apply_symm_apply (y a))

/-- The two comparison maps compose to the identity on the Čech complex of the reindexed
family. -/
theorem bwd_comp_fwd (n : ℕ) : bwd U P e n ≫ fwd U P e n = 𝟙 _ :=
  hom_ext (fun i ↦ U (e i)) P fun x ↦ by
    rw [Category.id_comp, Category.assoc]
    exact ((congrArg (bwd U P e n ≫ ·) (fwd_comp_π U P e n x)).trans
      (bwd_comp_π U P e n (fun a ↦ e (x a)))).trans
        (pi_congr (fun i ↦ U (e i)) P (funext fun a ↦ e.symm_apply_apply (x a)))

/-- The components of `fwd` followed by the Čech differential are alternating sums of restrictions
along the face maps. -/
theorem fwd_comp_d_comp_π (n : ℕ) (x : Fin (n + 2) → ι') :
    fwd U P e n ≫ ((cechComplexFunctor (fun i ↦ U (e i))).obj P).d n (n + 1) ≫
        π (fun i ↦ U (e i)) P (n + 1) x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (π U P n ((fun a ↦ e (x a)) ∘ i.succAbove) ≫
          P.map (interMap U (fun a ↦ e (x a)) i.succAbove).op) := by
  rw [d_comp_π, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_zsmul, fwd_comp_π_assoc]
  exact rfl

/-- The components of the Čech differential followed by `fwd` are alternating sums of restrictions
along the face maps. -/
theorem d_comp_fwd_comp_π (n : ℕ) (x : Fin (n + 2) → ι') :
    ((cechComplexFunctor U).obj P).d n (n + 1) ≫ fwd U P e (n + 1) ≫
        π (fun i ↦ U (e i)) P (n + 1) x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (π U P n ((fun a ↦ e (x a)) ∘ i.succAbove) ≫
          P.map (interMap U (fun a ↦ e (x a)) i.succAbove).op) :=
  (congrArg (((cechComplexFunctor U).obj P).d n (n + 1) ≫ ·)
      (fwd_comp_π U P e (n + 1) x)).trans (d_comp_π U P n (fun a ↦ e (x a)))

/-- The maps `fwd` commute with the Čech differentials. -/
theorem fwd_comm (n : ℕ) :
    fwd U P e n ≫ ((cechComplexFunctor (fun i ↦ U (e i))).obj P).d n (n + 1) =
      ((cechComplexFunctor U).obj P).d n (n + 1) ≫ fwd U P e (n + 1) :=
  hom_ext (fun i ↦ U (e i)) P fun x ↦ by
    rw [Category.assoc, Category.assoc]
    exact (fwd_comp_d_comp_π U P e n x).trans (d_comp_fwd_comp_π U P e n x).symm

/-- The Čech complexes of a family and of its reindexing along an equivalence are isomorphic. -/
noncomputable def cechIso :
    (cechComplexFunctor U).obj P ≅ (cechComplexFunctor (fun i ↦ U (e i))).obj P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := fwd U P e n
        inv := bwd U P e n
        hom_inv_id := fwd_comp_bwd U P e n
        inv_hom_id := bwd_comp_fwd U P e n })
    (fun i j hij ↦ by
      obtain rfl : j = i + 1 := hij.symm
      exact fwd_comm U P e i)

/-- If the Čech cohomology of `U` vanishes in degree `n`, so does that of the reindexed family. -/
theorem isZero_homology_of_reindex [CategoryWithHomology A] (n : ℕ)
    (h : IsZero (((cechComplexFunctor U).obj P).homology n)) :
    IsZero (((cechComplexFunctor (fun i ↦ U (e i))).obj P).homology n) :=
  h.of_iso
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n).mapIso (cechIso U P e)).symm

end DCAG.CategoryTheory.CechReindex

end
