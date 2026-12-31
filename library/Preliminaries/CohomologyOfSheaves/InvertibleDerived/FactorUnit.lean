/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedFactorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The factors of the structure sheaf as images of idempotents

Let $(e_n)$ be a locally finite family of orthogonal idempotents of $\Gamma(X, \mathcal O_X)$ with
sum $1$.  The $\mathcal O_X$-module $e_n \mathcal O_X$ is the image of multiplication by $e_n$ on
$\mathcal O_X$.  Every functor preserves the image of an idempotent.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.mapSplitObjIso`: a functor preserves the image of an
  idempotent.
* `DCAG.Cohomology.InvertibleDerived.LocallyFiniteIdempotents.toOXModUnitIso`: $e_n \mathcal O_X$ is
  the image of multiplication by $e_n$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal

universe u

namespace DCAG.Cohomology.InvertibleDerived

section Generic

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C]

/-- If $\iota \colon A \to B$ and $\pi \colon B \to A$ satisfy $\pi \circ \iota = 1$, then $A$ is
the image of the idempotent $\iota \circ \pi$. -/
def isoSplitObjOfRetract {A B : C} (ι : A ⟶ B) (π : B ⟶ A) (h₁ : ι ≫ π = 𝟙 A)
    {p : B ⟶ B} (h₂ : π ≫ ι = p) : A ≅ splitObj p where
  hom := kernel.lift _ ι (by
    rw [Preadditive.comp_sub, Category.comp_id, ← h₂, ← Category.assoc, h₁, Category.id_comp,
      sub_self])
  inv := splitι p ≫ π
  hom_inv_id := by rw [← Category.assoc, kernel.lift_ι, h₁]
  inv_hom_id := by
    have hp : p ≫ p = p := by
      rw [← h₂, Category.assoc, ← Category.assoc ι, h₁, Category.id_comp]
    rw [← cancel_mono (splitι p), Category.assoc, kernel.lift_ι, Category.assoc, h₂,
      Category.id_comp, splitι_comp hp]

variable {D : Type*} [Category* D] [Preadditive D] [HasKernels D]

/-- A functor $F$ maps the image of an idempotent $p$ to the image of $F(p)$. -/
@[sga "4 I 8.7.8" "special case"]
def mapSplitObjIso (F : C ⥤ D) {K : C} {p : K ⟶ K} (hp : p ≫ p = p) :
    F.obj (splitObj p) ≅ splitObj (F.map p) :=
  isoSplitObjOfRetract (F.map (splitι p)) (F.map (splitπ hp))
    (by rw [← F.map_comp, splitι_splitπ, F.map_id]) (by rw [← F.map_comp, splitπ_splitι])

end Generic

variable {X : RingedSpace.{u, u}}

namespace LocallyFiniteIdempotents

variable (E : LocallyFiniteIdempotents X) (n : ℤ)

/-- $e_n \mathcal O_X$ as an $\mathcal O_X$-module. It is reducible, being the restriction of
scalars of the unit module. -/
abbrev factorUnit : Mod X.sheaf :=
  (SheafOfModules.restrictScalars
    ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (E.proj n))).obj
      (SheafOfModules.unit _)

/-- The projection $\mathcal O_X \to e_n \mathcal O_X$, $s \mapsto e_n s$, as a morphism of
$\mathcal O_X$-modules. -/
def unitToFactor : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf) ⟶
    E.factorUnit n :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (E.toCornerHom n U.unop).toAddMonoidHom
      naturality := fun U V f ↦ by
        ext s
        exact (E.toCorner_naturality n f s).symm }
    fun U r m ↦ (E.toCornerHom n U.unop).map_mul r m⟩

/-- The inclusion $e_n \mathcal O_X \to \mathcal O_X$, as a morphism of $\mathcal O_X$-modules. -/
def factorToUnit : E.factorUnit n ⟶
    SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf) :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun c ↦ (c : E.Corner n U.unop).1
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun U V f ↦ by
        ext c
        rfl }
    fun U r c ↦ by
      have h : ∀ r' : X.presheaf.obj U, (globalRes (E.e n) U.unop * r') *
          (c : E.Corner n U.unop).1 = r' * (c : E.Corner n U.unop).1 := fun r' ↦ by
        rw [mul_comm (globalRes (E.e n) U.unop) r', mul_assoc, E.mem_corner n c]
      exact h r⟩

/-- The composite $e_n \mathcal O_X \to \mathcal O_X \to e_n \mathcal O_X$ is the identity. -/
theorem factorToUnit_unitToFactor :
    E.factorToUnit n ≫ E.unitToFactor n = 𝟙 _ := by
  ext U c
  exact LocallyFiniteIdempotents.Corner.ext E (E.mem_corner n c)

/-- The composite $\mathcal O_X \to e_n \mathcal O_X \to \mathcal O_X$ is multiplication by
$e_n$. -/
theorem unitToFactor_factorToUnit :
    E.unitToFactor n ≫ E.factorToUnit n = smulHom (E.e n) _ := by
  ext U
  exact (E.toCorner_val n 1).trans (smul_eq_mul _ _).symm

/-- $e_n \mathcal O_X$ is the image of multiplication by $e_n$ on $\mathcal O_X$. -/
def toOXModUnitIso :
    (E.productDecomposition.toOXMod n).obj (SheafOfModules.unit _) ≅
      splitObj (smulHom (E.e n) (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        X.sheaf))) :=
  (eqToIso (congrArg SheafOfModules.restrictScalars (E.productDecomposition_proj n))).app _ ≪≫
    isoSplitObjOfRetract (E.factorToUnit n) (E.unitToFactor n) (E.factorToUnit_unitToFactor n)
      (E.unitToFactor_factorToUnit n)

end LocallyFiniteIdempotents

end DCAG.Cohomology.InvertibleDerived

end
