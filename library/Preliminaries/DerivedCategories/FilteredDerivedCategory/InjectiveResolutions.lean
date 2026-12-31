/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/FilteredDerivedCategory/InjectiveResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.HomologicalAlgebra.Filtration.Basic

/-!
# Additive functors on filtered objects and complexes of injective objects

## Main definitions

* `CategoryTheory.FilteredObject.mapOfMono`: the image of a filtered object under a functor that
  maps the inclusions of the steps to monomorphisms.
* `CochainComplex.cokernelMapIsoOfInjective`: an additive functor commutes with the cokernel of a
  monomorphism from a complex of injective objects.
-/

@[expose] public section

open CategoryTheory Limits

universe v v' u u'

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {I : Type*} [Category* I]

/-- The image `G(A)` of a filtered object `A` under a functor `G` that maps the inclusions `F^i A ⟶
A` to monomorphisms: the object `G(A.X)` with the steps `G(F^i A)`. -/
@[implicit_reducible]
def mapOfMono (G : C ⥤ D) (A : FilteredObject C I)
    (h : ∀ i, Mono (G.map (A.filtration.ι.app i))) : FilteredObject D I where
  X := G.obj A.X
  filtration := ⟨{
    obj i := MonoOver.mk (G.map (A.filtration.ι.app i))
    map f := MonoOver.homMk (G.map (A.filtration.step f)) (by
      simp [← G.map_comp])
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }⟩

variable (G : C ⥤ D) (A : FilteredObject C I) (h : ∀ i, Mono (G.map (A.filtration.ι.app i)))

/-- The underlying object of `G(A)` is `G` of the underlying object of `A`. -/
@[simp] lemma mapOfMono_X : (A.mapOfMono G h).X = G.obj A.X := rfl

/-- The inclusion of the `i`-th step of `G(A)` is `G` of the inclusion `F^i A ⟶ A`. -/
@[simp] lemma mapOfMono_filtration_ι_app (i : I) :
    (A.mapOfMono G h).filtration.ι.app i = G.map (A.filtration.ι.app i) := rfl

/-- The steps of `G(A)` are `G` of the steps of `A`. -/
@[simp] lemma mapOfMono_filtration_step {i j : I} (f : i ⟶ j) :
    (A.mapOfMono G h).filtration.step f = G.map (A.filtration.step f) := rfl

end CategoryTheory.FilteredObject

namespace CochainComplex

section

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.Additive]

/-- Let `T` be an additive functor and `f : X ⟶ Y` a monomorphism of complexes such that `X` has
injective terms. Then `Coker(T(f)) ≅ T(Coker(f))`. -/
noncomputable def cokernelMapIsoOfInjective {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f]
    (hX : ∀ n, Injective (X.X n)) :
    cokernel ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≅
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cokernel f) := by
  let S : ShortComplex (CochainComplex A ℤ) := ShortComplex.mk f (cokernel.π f) (by simp)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have hS' : (S.map (T.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    have hn : (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).ShortExact :=
      hS.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    have : Injective (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).X₁ := hX n
    exact (hn.splittingOfInjective.map T).shortExact
  have := hS'.epi_g
  exact (hS'.exact.gIsCokernel).coconePointUniqueUpToIso (cokernelIsCokernel _) |>.symm

end

end CochainComplex
