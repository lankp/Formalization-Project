/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexOfAFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Preliminaries.Tags.StacksAttribute

/-!
# The Čech complex of a family of morphisms

Let `{U_i ⟶ X}` be a family of morphisms of a category `C` whose finite nonempty fibre products
`U_{i_0} ×_X ⋯ ×_X U_{i_p}` exist, and let `F` be an additive presheaf on `C`. The Čech complex of
`F` has the term `∏_{(i_0, …, i_p)} F(U_{i_0} ×_X ⋯ ×_X U_{i_p})` in degree `p` and the alternating
sum of the restrictions as differential. Its cohomology is the Čech cohomology of `F`.

## Main definitions

* `DCAG.CechSite.cechSimplicialObject`: the simplicial formal coproduct of the fibre products.
* `DCAG.CechSite.cechComplexFunctor` and `DCAG.CechSite.cechComplex`: the Čech complex.
* `DCAG.CechSite.cechCohomology`: the Čech cohomology.

## Implementation notes

The fibre products over `X` are the products in the category `Over X`. Only those of members of the
family have to exist, whereas Mathlib's `CategoryTheory.cechComplexFunctor` for the family of
objects of `Over X` needs all finite products in `Over X`.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public section

universe t w v v' u u' uA vA

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)

/-- The formal coproduct, indexed by `α`-tuples from `E`, of the corresponding fibre products
over `X`. -/
@[implicit_reducible]
noncomputable def cechFormalCoproduct (α : Type t)
    [∀ i : α → E.I₀, HasProduct (fun a ↦ Over.mk (E.f (i a)))] :
    FormalCoproduct.{max w t} (Over X) where
  I := α → E.I₀
  obj i := ∏ᶜ (fun a ↦ Over.mk (E.f (i a)))

/-- Reindexing tuples induces the corresponding map between the formal coproducts of fibre
products. -/
@[implicit_reducible]
noncomputable def cechFormalCoproductMap {α β : Type t}
    [hα : ∀ i : α → E.I₀, HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    [hβ : ∀ i : β → E.I₀, HasProduct (fun b ↦ Over.mk (E.f (i b)))]
    (g : α → β) : cechFormalCoproduct E β ⟶ cechFormalCoproduct E α where
  f i := i ∘ g
  φ i := Pi.lift fun a ↦ Pi.π (fun b ↦ Over.mk (E.f (i b))) (g a)

/-- The projection of index `a` of `cechFormalCoproductMap g` is the projection of index `g a`. -/
@[reassoc]
lemma cechFormalCoproductMap_φ_comp_π {α β : Type t}
    [∀ i : α → E.I₀, HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    [∀ i : β → E.I₀, HasProduct (fun b ↦ Over.mk (E.f (i b)))]
    (g : α → β) (i : β → E.I₀) (a : α) :
    (cechFormalCoproductMap E g).φ i ≫ Pi.π (fun a ↦ Over.mk (E.f (i (g a)))) a =
      Pi.π (fun b ↦ Over.mk (E.f (i b))) (g a) :=
  Pi.lift_comp_π _ _

/-- Reindexing along the identity is the identity. -/
@[simp]
lemma cechFormalCoproductMap_id (α : Type t)
    [hα : ∀ i : α → E.I₀, HasProduct (fun a ↦ Over.mk (E.f (i a)))] :
    cechFormalCoproductMap E (id : α → α) = 𝟙 _ :=
  FormalCoproduct.hom_ext rfl fun i ↦ Pi.hom_ext _ _ fun a ↦ by
    simpa using cechFormalCoproductMap_φ_comp_π E id i a

/-- Reindexing is contravariantly functorial. -/
@[reassoc]
lemma cechFormalCoproductMap_comp {α β γ : Type t}
    [hα : ∀ i : α → E.I₀, HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    [hβ : ∀ i : β → E.I₀, HasProduct (fun b ↦ Over.mk (E.f (i b)))]
    [hγ : ∀ i : γ → E.I₀, HasProduct (fun c ↦ Over.mk (E.f (i c)))]
    (g : α → β) (h : β → γ) :
    cechFormalCoproductMap E (h ∘ g) =
      cechFormalCoproductMap E h ≫ cechFormalCoproductMap E g :=
  FormalCoproduct.hom_ext rfl fun i ↦ Pi.hom_ext _ _ fun a ↦ by
    simp only [FormalCoproduct.category_comp_f, eqToHom_refl, Category.comp_id,
      FormalCoproduct.category_comp_φ, Category.assoc]
    exact (cechFormalCoproductMap_φ_comp_π E (h ∘ g) i a).trans
      ((congrArg ((cechFormalCoproductMap E h).φ i ≫ ·)
        (cechFormalCoproductMap_φ_comp_π E g (i ∘ h) a)).trans
          (cechFormalCoproductMap_φ_comp_π E h i (g a))).symm

/-- The simplicial formal coproduct of all finite nonempty fibre products of the family `E`. -/
@[implicit_reducible]
noncomputable def cechSimplicialObject
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (i a)))] :
    SimplicialObject (FormalCoproduct.{w} (Over X)) where
  obj n := cechFormalCoproduct E (ToType n.unop)
  map f := cechFormalCoproductMap E f.unop.toOrderHom.toFun
  map_id _ := cechFormalCoproductMap_id E _
  map_comp f g := by
    simpa [Function.comp_def] using cechFormalCoproductMap_comp E
      g.unop.toOrderHom.toFun f.unop.toOrderHom.toFun

/-- The Čech complex construction, as a functor of the presheaf. -/
@[implicit_reducible]
noncomputable def cechComplexFunctor
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (i a)))] :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  (Functor.whiskeringLeft (Over X)ᵒᵖ Cᵒᵖ A).obj (Over.forget X).op ⋙
    FormalCoproduct.cochainComplexFunctor (cechSimplicialObject E)

/-- The Čech complex associated to an additive presheaf and a family of morphisms with fixed
target whose finite nonempty fibre products exist. -/
@[stacks 03AM "the Čech complex",
  stacks 03OL "the Čech complex of an abelian presheaf along a family with fixed target",
  stacks 03AL "the alternating-sum differential of the Čech complex",
  sga "4 V 2.4.3" "Čech complex"]
noncomputable abbrev cechComplex
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (F : Cᵒᵖ ⥤ A) : CochainComplex A ℕ :=
  (cechComplexFunctor E).obj F

/-- The degree-`n` Čech cohomology object of a presheaf with respect to a family of morphisms
with fixed target. For abelian-group-valued presheaves this is the Čech cohomology group. -/
@[stacks 03AM "the Čech cohomology groups",
  stacks 03OL "the Čech cohomology groups, as the cohomology of the Čech complex",
  sga "4 V 2.4.3" "Čech cohomology of 𝒰"]
noncomputable abbrev cechCohomology
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Abelian A]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (F : Cᵒᵖ ⥤ A) (n : ℕ) : A :=
  (cechComplex E F).homology n

/-- Evaluating a presheaf at a formal coproduct is the product of its evaluations at the
summands. -/
noncomputable def evalOpCompEvaluationIso
    {D : Type u} [Category.{v} D] {A : Type uA} [Category.{vA} A]
    [HasProducts.{w} A] (T : FormalCoproduct.{w} D) :
    FormalCoproduct.evalOp D A ⋙ (evaluation _ _).obj (op T) ≅
      (Functor.whiskeringLeft _ _ A).obj
        (Discrete.functor (fun i : T.I ↦ op (T.obj i))) ⋙ lim :=
  NatIso.ofComponents (fun F ↦ Pi.isoLimit
    ((Discrete.functor (fun i : T.I ↦ op (T.obj i))) ⋙ F)) (by
      intro F G f
      apply limit.hom_ext
      intro ⟨i⟩
      simp [FormalCoproduct.evalOp])

/-- The complex of a cosimplicial object is a left exact functor of the cosimplicial object. -/
instance preservesFiniteLimits_alternatingCofaceMapComplex (A : Type uA) [Category.{vA} A]
    [Preadditive A] [HasFiniteLimits A] :
    PreservesFiniteLimits (AlgebraicTopology.alternatingCofaceMapComplex A) where
  preservesFiniteLimits J _ _ := HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesLimitsOfShape J
      ((evaluation SimplexCategory A).obj (SimplexCategory.mk n)))

/-- The Čech complex is a left exact functor of the presheaf. -/
instance preservesFiniteLimits_cechComplexFunctor {A : Type uA} [Category.{vA} A]
    [HasProducts.{w} A] [Preadditive A] [HasFiniteLimits A]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))] :
    PreservesFiniteLimits (cechComplexFunctor (A := A) E) := by
  have : PreservesFiniteLimits (FormalCoproduct.evalOp.{w} (Over X) A) :=
    preservesFiniteLimits_of_evaluation _ fun T ↦
      preservesFiniteLimits_of_natIso (evalOpCompEvaluationIso T.unop).symm
  exact inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft (Over X)ᵒᵖ Cᵒᵖ A).obj (Over.forget X).op ⋙
      (FormalCoproduct.evalOp (Over X) A ⋙ (Functor.whiskeringLeft _ _ A).obj
        (cechSimplicialObject E).rightOp) ⋙ AlgebraicTopology.alternatingCofaceMapComplex A))

end DCAG.CechSite
