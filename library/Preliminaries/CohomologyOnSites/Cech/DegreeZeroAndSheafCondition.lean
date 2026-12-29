/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/DegreeZeroAndSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
import Preliminaries.Tags.StacksAttribute

/-!
# Degree-zero Čech cohomology and the sheaf condition

Stacks 03AN characterises abelian sheaves by their degree-zero Čech cohomology: an abelian
presheaf on a site is a sheaf exactly when, for every covering family, restriction from
sections over the covered object to the degree-zero Čech cohomology of the family is
bijective.

Degree-zero Čech cohomology is presented here as the additive group of matching families,
`PreZeroHypercover.IsMatching` cut out inside the product of the sections over the members of
the family. That presentation needs no fibre products at all, and the sheaf condition in
that form is Mathlib's; the comparison `cechCohomologyZeroEquiv` identifies it with the
degree-zero homology of the Čech complex of Stacks 03AM whenever the products forming that
complex exist, so the criterion also holds in the Čech-complex formulation.

## Implementation notes

Covering families in the criterion are indexed in `Type (max u v)`, which is large enough to
represent every covering sieve on a category `Category.{v, u}`. The comparison with the Čech
complex goes through the kernel of the degree-zero differential: a cochain in degree zero is
a family of sections indexed by singletons, and the singleton iterated fibre product is
canonically isomorphic to the member itself, which is what `singletonProjection` records; the
differential vanishes on such a cochain exactly when the family is matching.

## References

* [Stacks Project, Tag 03AN](https://stacks.math.columbia.edu/tag/03AN)
* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public section

universe a w v u

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C]

section

/-- A product of abelian groups is the group of families: `Pi.π` assembles into an additive
equivalence with the dependent function type. -/
public noncomputable def productAddEquiv {ι : Type w} (G : ι → AddCommGrpCat.{a})
    [HasProduct G] : (∏ᶜ G : AddCommGrpCat.{a}) ≃+ ∀ i, G i := by
  let f : (∏ᶜ G : AddCommGrpCat.{a}) →+ ∀ i, G i :=
    { toFun := fun x i ↦ Pi.π G i x
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  refine AddEquiv.ofBijective f ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
  · change (fun i ↦ Pi.π G i x) = (fun i ↦ Pi.π G i y) at h
    have hh : AddCommGrpCat.ofHom (uliftZMultiplesHom _ x) =
        AddCommGrpCat.ofHom (uliftZMultiplesHom _ y) := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      ext n
      change Pi.π G i (n.down • x) = Pi.π G i (n.down • y)
      simpa only [map_zsmul] using congrArg (fun z ↦ n.down • z) (congrFun h i)
    have hh' := ConcreteCategory.congr_hom hh (ULift.up (1 : ℤ))
    change (1 : ℤ) • x = (1 : ℤ) • y at hh'
    simpa using hh'
  · refine ⟨Pi.lift (fun i ↦ AddCommGrpCat.ofHom (uliftZMultiplesHom _ (s i)))
      (ULift.up (1 : ℤ)), ?_⟩
    ext i
    change Pi.π G i (Pi.lift (fun j ↦ AddCommGrpCat.ofHom
      (uliftZMultiplesHom _ (s j))) (ULift.up (1 : ℤ))) = _
    rw [← ConcreteCategory.comp_apply, Pi.lift_comp_π]
    change (1 : ℤ) • s i = s i
    exact one_zsmul _

/-- The projection from the iterated fibre product over a one-element family to its single
member. It is an isomorphism, by `singletonProjection_isIso`. -/
public noncomputable abbrev singletonProjection {X : C} (E : PreZeroHypercover.{w} X)
    (i : E.I₀) :
    (∏ᶜ (fun _ : Fin 1 ↦ Over.mk (E.f i)) : Over X) ⟶ Over.mk (E.f i) :=
  Pi.π _ 0

/-- The projection out of a one-fold product is an isomorphism. -/
public lemma singletonProjection_isIso {X : C}
    (E : PreZeroHypercover.{w} X) (i : E.I₀) : IsIso (singletonProjection E i) := by
  change IsIso ((productUniqueIso (fun _ : Fin 1 ↦ Over.mk (E.f i))).hom)
  infer_instance

attribute [local instance] singletonProjection_isIso

/-- Restricting along `g.left` and then `f.left` is the identity when `f ≫ g = 𝟙 _`. -/
private theorem map_left_op_map_left_op_apply {X : C} (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})
    {A B : Over X} (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A) (x : F.obj (op A.left)) :
    F.map f.left.op (F.map g.left.op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, ← Over.comp_left, h, Over.id_left, op_id, F.map_id]
  rfl

section Comparison

variable {X : C} (E : PreZeroHypercover.{w} X)
    [HasProducts.{w} AddCommGrpCat.{a}]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})

/-- The factor of the degree-`n` term of the Čech complex indexed by `k`: the sections of the
presheaf over the iterated fibre product of the members `E.X (k j)`. -/
public noncomputable abbrev cochainFactor (n : ℕ) (k : Fin (n + 1) → E.I₀) :=
  F.obj (op ((∏ᶜ (fun j ↦ Over.mk (E.f (k j))) : Over X).left))

/-- The degree-zero Čech cochain attached to a family of sections of the members of `E`,
restricting the section indexed by `k 0` along the singleton projection. -/
public noncomputable def familyToCochain :
    (∀ i, F.obj (op (E.X i))) →+ (cechComplex E F).X 0 :=
  (productAddEquiv (cochainFactor E F 0)).symm.toAddMonoidHom.comp
    (AddMonoidHom.pi fun k ↦
      (F.map (Pi.π (fun j : Fin 1 ↦ Over.mk (E.f (k j))) 0).left.op).hom.comp
        (Pi.evalAddMonoidHom _ (k 0)))

/-- The components of `familyToCochain`. -/
public lemma familyToCochain_π (s : ∀ i, F.obj (op (E.X i)))
    (k : Fin 1 → E.I₀) :
    Pi.π (cochainFactor E F 0) k (familyToCochain E F s) =
      F.map (Pi.π (fun j : Fin 1 ↦ Over.mk (E.f (k j))) 0).left.op (s (k 0)) :=
  congrFun ((productAddEquiv (cochainFactor E F 0)).apply_symm_apply _) k

/-- The family of sections underlying a degree-zero Čech cochain, obtained by transporting
the component at the singleton `{i}` back along the singleton projection. -/
public noncomputable def cochainToFamily :
    ((cechComplex E F).X 0 : Type a) →+ ∀ i, F.obj (op (E.X i)) :=
  AddMonoidHom.pi fun i ↦
    (F.map (inv (singletonProjection E i)).left.op).hom.comp
      (Pi.π (cochainFactor E F 0) (fun _ ↦ i)).hom

/-- `cochainToFamily` is a right inverse of `familyToCochain`. -/
public lemma familyToCochain_cochainToFamily (x : (cechComplex E F).X 0) :
    familyToCochain E F (cochainToFamily E F x) = x := by
  apply (productAddEquiv (cochainFactor E F 0)).injective
  ext k
  change Pi.π (cochainFactor E F 0) k (familyToCochain E F (cochainToFamily E F x)) = _
  rw [familyToCochain_π]
  obtain ⟨i, rfl⟩ : ∃ i, k = fun _ ↦ i := ⟨k 0, funext fun j ↦ congrArg k (Fin.eq_zero j)⟩
  exact map_left_op_map_left_op_apply F _ _ (IsIso.hom_inv_id _) _

end Comparison

end

end DCAG.CechSite
