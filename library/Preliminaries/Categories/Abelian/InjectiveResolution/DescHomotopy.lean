/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/InjectiveResolution/DescHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Morphisms from an injective resolution into a complex of injective objects

Let `I` be an injective resolution of `Y` and `K` a complex of injective objects. Two morphisms
`I ⟶ K` that agree on `Y` are homotopic. Mathlib's `CategoryTheory.InjectiveResolution.descHomotopy`
is the case where `K` is an injective resolution. -/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v u v₂ u₂

namespace CategoryTheory

open Injective

namespace InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {Y : C} {I : InjectiveResolution Y} {K : CochainComplex C ℕ} [∀ n, Injective (K.X n)]

/-- An auxiliary definition for `descHomotopyZero'`. -/
def descHomotopyZeroZero' (f : I.cocomplex ⟶ K) (comm : I.ι ≫ f = 0) :
    I.cocomplex.X 1 ⟶ K.X 0 :=
  I.exact₀.descToInjective (f.f 0) (congr_fun (congr_arg HomologicalComplex.Hom.f comm) 0)

/-- The degree-zero component of `f` factors through `descHomotopyZeroZero' f comm`. -/
@[reassoc (attr := simp)]
lemma comp_descHomotopyZeroZero' (f : I.cocomplex ⟶ K) (comm : I.ι ≫ f = 0) :
    I.cocomplex.d 0 1 ≫ descHomotopyZeroZero' f comm = f.f 0 :=
  I.exact₀.comp_descToInjective _ _

/-- An auxiliary definition for `descHomotopyZero'`. -/
def descHomotopyZeroOne' (f : I.cocomplex ⟶ K) (comm : I.ι ≫ f = (0 : _ ⟶ K)) :
    I.cocomplex.X 2 ⟶ K.X 1 :=
  (I.exact_succ 0).descToInjective (f.f 1 - descHomotopyZeroZero' f comm ≫ K.d 0 1)
    (by rw [Preadditive.comp_sub, comp_descHomotopyZeroZero'_assoc f comm,
          HomologicalComplex.Hom.comm, sub_self])

/-- The defining property of `descHomotopyZeroOne'`. -/
@[reassoc (attr := simp)]
lemma comp_descHomotopyZeroOne' (f : I.cocomplex ⟶ K) (comm : I.ι ≫ f = (0 : _ ⟶ K)) :
    I.cocomplex.d 1 2 ≫ descHomotopyZeroOne' f comm =
      f.f 1 - descHomotopyZeroZero' f comm ≫ K.d 0 1 :=
  (I.exact_succ 0).comp_descToInjective _ _

/-- An auxiliary definition for `descHomotopyZero'`. -/
def descHomotopyZeroSucc' (f : I.cocomplex ⟶ K) (n : ℕ) (g : I.cocomplex.X (n + 1) ⟶ K.X n)
    (g' : I.cocomplex.X (n + 2) ⟶ K.X (n + 1))
    (w : f.f (n + 1) = I.cocomplex.d (n + 1) (n + 2) ≫ g' + g ≫ K.d n (n + 1)) :
    I.cocomplex.X (n + 3) ⟶ K.X (n + 2) :=
  (I.exact_succ (n + 1)).descToInjective (f.f (n + 2) - g' ≫ K.d _ _) (by
      dsimp
      rw [Preadditive.comp_sub, ← HomologicalComplex.Hom.comm, w, Preadditive.add_comp,
        Category.assoc, Category.assoc, HomologicalComplex.d_comp_d, comp_zero,
        add_zero, sub_self])

/-- The defining property of `descHomotopyZeroSucc'`. -/
@[reassoc (attr := simp)]
lemma comp_descHomotopyZeroSucc' (f : I.cocomplex ⟶ K) (n : ℕ)
    (g : I.cocomplex.X (n + 1) ⟶ K.X n) (g' : I.cocomplex.X (n + 2) ⟶ K.X (n + 1))
    (w : f.f (n + 1) = I.cocomplex.d (n + 1) (n + 2) ≫ g' + g ≫ K.d n (n + 1)) :
    I.cocomplex.d (n + 2) (n + 3) ≫ descHomotopyZeroSucc' f n g g' w =
      f.f (n + 2) - g' ≫ K.d _ _ :=
  (I.exact_succ (n + 1)).comp_descToInjective _ _

/-- A morphism from an injective resolution `I` of `Y` to a cochain complex `K` of injective
objects which vanishes on `I.ι` is homotopic to zero. -/
def descHomotopyZero' (f : I.cocomplex ⟶ K) (comm : I.ι ≫ f = 0) : Homotopy f 0 :=
  Homotopy.mkCoinductive _ (descHomotopyZeroZero' f comm) (by simp)
    (descHomotopyZeroOne' f comm) (by simp) (fun n ⟨g, g', w⟩ ↦
    ⟨descHomotopyZeroSucc' f n g g' (by simp only [w, add_comm]), by simp⟩)

/-- Two morphisms from an injective resolution `I` of `Y` to a cochain complex `K` of injective
objects which agree on `I.ι` are homotopic. -/
def descHomotopy' (g h : I.cocomplex ⟶ K) (w : I.ι ≫ g = I.ι ≫ h) : Homotopy g h :=
  Homotopy.equivSubZero.invFun
    (descHomotopyZero' _ (by rw [Preadditive.comp_sub, w, sub_self]))

omit [∀ n, Injective (K.X n)] in
/-- A morphism out of `I.ι` is determined by its degree-zero component, so the hypothesis of
`descHomotopy'` may be checked in degree zero. -/
lemma ι_comp_ext (g h : I.cocomplex ⟶ K) (w : I.ι.f 0 ≫ g.f 0 = I.ι.f 0 ≫ h.f 0) :
    I.ι ≫ g = I.ι ≫ h := by
  ext
  simpa using w

/-- Two morphisms from an injective resolution `I` of `Y` to a cochain complex `K` of injective
objects which agree on `I.ι` induce the same maps on the homology of the image under an additive
functor `F`. -/
theorem homologyMap_mapHomologicalComplex_map_eq {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (g h : I.cocomplex ⟶ K) (w : I.ι ≫ g = I.ι ≫ h) (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) n =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map h) n :=
  (F.mapHomotopy (descHomotopy' g h w)).homologyMap_eq n

end InjectiveResolution

end CategoryTheory

end
