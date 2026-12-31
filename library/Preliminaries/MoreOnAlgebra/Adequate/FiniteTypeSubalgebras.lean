/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Adequate/FiniteTypeSubalgebras.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Adjoin.FG
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.Factorization
public import Preliminaries.Tags.StacksAttribute

/-!
# An algebra is the filtered colimit of its finitely generated subalgebras

## Main definitions

* `DCAG.Adequate.FgSubalgebras`: the finitely generated `A`-subalgebras of an `A`-algebra `R`,
  ordered by inclusion.
* `DCAG.Adequate.fgSubalgebraDiagram`: the diagram of `A`-algebras that they form.
* `DCAG.Adequate.fgSubalgebraCocone`: its cocone with vertex `R`.

## Main results

* `DCAG.Adequate.isColimitFgSubalgebraCocone`: `R` is the colimit of its finitely generated
  subalgebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Adequate

variable (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]

/-- The finitely generated `A`-subalgebras of `R`, ordered by inclusion. -/
abbrev FgSubalgebras := {T : Subalgebra A R // T.FG}

/-- The diagram of the finitely generated `A`-subalgebras of `R` with the inclusions as morphisms.
-/
abbrev fgSubalgebraDiagram : FgSubalgebras A R ⥤ CommAlgCat.{u} A where
  obj T := CommAlgCat.of A T.val
  map f := CommAlgCat.ofHom (Subalgebra.inclusion (leOfHom f))

/-- The cocone of the finitely generated subalgebras of `R` with vertex `R`, given by the
inclusions. -/
abbrev fgSubalgebraCocone : Cocone (fgSubalgebraDiagram A R) where
  pt := CommAlgCat.of A R
  ι.app T := CommAlgCat.ofHom T.val.val

/-- The finitely generated subalgebras of `R` form a directed family. -/
theorem fgSubalgebras_directed :
    Directed (· ≤ ·) (fun T : FgSubalgebras A R ↦ T.val) :=
  fun T U ↦ ⟨⟨T.val ⊔ U.val, T.property.sup U.property⟩, le_sup_left, le_sup_right⟩

/-- The finitely generated subalgebras of `R` form a directed order. -/
instance fgSubalgebras_isDirectedOrder : IsDirectedOrder (FgSubalgebras A R) :=
  ⟨fgSubalgebras_directed A R⟩

/-- There is a finitely generated subalgebra of `R`. -/
instance fgSubalgebras_nonempty : Nonempty (FgSubalgebras A R) :=
  ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

/-- The supremum of the finitely generated subalgebras of `R` is `R`. -/
theorem fgSubalgebras_iSup_eq_top :
    (⨆ T : FgSubalgebras A R, T.val) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro x _
  exact (le_iSup (fun T : FgSubalgebras A R ↦ T.val)
    ⟨Algebra.adjoin A ({x} : Finset R), Subalgebra.fg_adjoin_finset _⟩)
      (Algebra.subset_adjoin (by simp))

/-- An `A`-algebra is the filtered colimit of its finitely generated subalgebras. -/
noncomputable def isColimitFgSubalgebraCocone : IsColimit (fgSubalgebraCocone A R) := by
  classical
  let lift (s : Cocone (fgSubalgebraDiagram A R)) : R →ₐ[A] s.pt :=
    (Subalgebra.iSupLift (B := (s.pt : Type u)) (fun T : FgSubalgebras A R ↦ T.val)
      (fgSubalgebras_directed A R) (fun T ↦ show T.val →ₐ[A] s.pt from (s.ι.app T).hom)
      (fun T U h ↦ by
        ext x
        exact (ConcreteCategory.congr_hom (s.w (homOfLE h)) x).symm)
      ⊤ (by rw [fgSubalgebras_iSup_eq_top])).comp Algebra.toTop
  have lift_val (s : Cocone (fgSubalgebraDiagram A R)) (T : FgSubalgebras A R)
      (x : T.val) : lift s x.val = (s.ι.app T).hom x :=
    Subalgebra.iSupLift_inclusion (fun T : FgSubalgebras A R ↦ T.val)
      (dir := fgSubalgebras_directed A R)
      (hf := fun T U h ↦ by
        ext x
        exact (ConcreteCategory.congr_hom (s.w (homOfLE h)) x).symm)
      (B := (s.pt : Type u)) (f := fun T ↦ show T.val →ₐ[A] s.pt from (s.ι.app T).hom) x le_top
  refine ⟨fun s ↦ CommAlgCat.ofHom (lift s), ?_, ?_⟩
  · intro s T
    ext x
    exact lift_val s T x
  · intro s m hm
    ext x
    let T : FgSubalgebras A R :=
      ⟨Algebra.adjoin A ({x} : Finset R), Subalgebra.fg_adjoin_finset _⟩
    let x' : T.val := ⟨x, Algebra.subset_adjoin (by simp)⟩
    exact (ConcreteCategory.congr_hom (hm T) x').trans (lift_val s T x').symm

end DCAG.Adequate

end
