/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorCommShiftTwo.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorCommShiftTwoField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; reduced to the
declarations that this library needs; names and docstrings.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison

/-!
# The canonical derived tensor product and the shifts

Let `(C, O)` be a small ringed site. The canonical derived tensor product of `D(O)` commutes with
the shifts in both variables, with the signs `(-1)^(p q)`. This structure is the one of the derived
functor of `- ⊗_O -`, carried over along the isomorphism of the two bifunctors.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int`: the structure carried over
  from the derived functor.

## Main results

* `CategoryTheory.Functor.CommShift.ofIso_eq`, `CategoryTheory.Functor.CommShift₂.ofIso_eq`: a
  structure for which an isomorphism commutes with the shifts is the one carried over along it.
* `DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq`: the structure
  of the canonical derived tensor product is the one carried over.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

namespace CommShift

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- Two structures of commutation with the shifts agree if their isomorphisms do. -/
theorem ext_of_commShiftIso {F : C ⥤ D} {d d' : F.CommShift A}
    (h : ∀ a : A, @commShiftIso _ _ _ _ F A _ _ _ d a = @commShiftIso _ _ _ _ F A _ _ _ d' a) :
    d = d' := by
  cases d
  cases d'
  obtain rfl : _ = _ := funext h
  rfl

/-- If an isomorphism `e : F ≅ G` commutes with the shifts for a structure on `G`, then this
structure is the one carried over from `F` along `e`. -/
theorem ofIso_eq {F G : C ⥤ D} (e : F ≅ G) [F.CommShift A] (d : G.CommShift A)
    (he : @NatTrans.CommShift _ _ _ _ F G e.hom A _ _ _ _ d) :
    ofIso e A = d := by
  refine ext_of_commShiftIso fun a ↦ Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  rw [ofIso_commShiftIso_hom_app, @NatTrans.shift_app_comm _ _ _ _ F G e.hom A _ _ _ _ d he a X,
    Iso.inv_hom_id_app_assoc]

end CommShift

namespace CommShift₂

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]

/-- Two structures of commutation with the shifts in two variables agree if they agree in each
variable. -/
theorem ext_of_commShiftObj {G : C₁ ⥤ C₂ ⥤ D} {h : CommShift₂Setup D M} {d d' : G.CommShift₂ h}
    (h₁ : ∀ X₁, commShiftObj (self := d) h X₁ = commShiftObj (self := d') h X₁)
    (h₂ : ∀ X₂, commShiftFlipObj (self := d) h X₂ = commShiftFlipObj (self := d') h X₂) :
    d = d' := by
  cases d
  cases d'
  obtain rfl : _ = _ := funext h₁
  obtain rfl : _ = _ := funext h₂
  rfl

/-- If an isomorphism `e : G ≅ G'` of bifunctors commutes with the shifts for a structure on `G'`,
then this structure is the one carried over from `G` along `e`. -/
theorem ofIso_eq {G G' : C₁ ⥤ C₂ ⥤ D} (e : G ≅ G') (h : CommShift₂Setup D M) [G.CommShift₂ h]
    (d : G'.CommShift₂ h) (he : @NatTrans.CommShift₂ _ _ _ _ _ _ M _ _ _ _ G G' e.hom h _ d) :
    ofIso e h = d :=
  ext_of_commShiftObj (fun X₁ ↦ CommShift.ofIso_eq (e.app X₁) _ (he.commShift_app X₁))
    (fun X₂ ↦ CommShift.ofIso_eq ((flipIso e).app X₂) _ (he.commShift_flipApp X₂))

end CommShift₂

end CategoryTheory.Functor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory kFlatQ_isLocalization kFlatQLeft_isLocalization

/-- The derived functor of `- ⊗_O -` commutes with the shifts in both variables. -/
instance derivedBifunctor_commShift₂Int :
    (derivedBifunctor (curriedTensor (Mod R))).CommShift₂Int := inferInstance

/-- The canonical derived tensor product commutes with the shifts in both variables, with the signs
`(-1)^(p q)`: the structure of the derived functor of `- ⊗_O -`, carried over along the isomorphism
`canonicalTensorIso`.  It is not an instance, because the canonical derived tensor product has this
structure already (`canonicalDerivedTensorProduct_commShift₂_eq`). -/
@[instance_reducible, stacks 06YU "compatibility with the shifts in both variables"]
def canonicalTensorCommShift₂Int :
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor R).CommShift₂Int :=
  Functor.CommShift₂.ofIsoInt (canonicalTensorIso R)

/-- For the derived tensor product as constructed, the isomorphism with the derived functor of
`- ⊗_O -` is the identity. -/
theorem derivedBifunctorTensorIso_construction_hom :
    (derivedBifunctorTensorIso R
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductConstruction R)).hom = 𝟙 _ :=
  Localization.natTrans₂_ext (kFlatComplexQ R) (kFlatComplexQ R)
    (kFlatComplexQuasiIso R) (kFlatComplexQuasiIso R) fun X₁ X₂ ↦
      (derivedBifunctorTensorIso_hom_app_app R _ X₁.1 X₂.1 X₁.2 X₂.2).trans (Iso.hom_inv_id _)

/-- The commutation of the canonical derived tensor product with the shifts is the one of the
derived functor of `- ⊗_O -`, carried over along `canonicalTensorIso`. -/
theorem canonicalDerivedTensorProduct_commShift₂_eq :
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).commShift₂ =
      canonicalTensorCommShift₂Int R := by
  have key : ∀ T, T = DCAG.DerivedTensor.RingedSite.derivedTensorProductConstruction R →
      T.commShift₂ = Functor.CommShift₂.ofIsoInt (derivedBifunctorTensorIso R T) := by
    rintro T rfl
    refine (Functor.CommShift₂.ofIso_eq _ _ _ ?_).symm
    rw [derivedBifunctorTensorIso_construction_hom]
    exact (inferInstance : NatTrans.CommShift₂ (𝟙 (derivedBifunctor (curriedTensor (Mod R))))
      CommShift₂Setup.int)
  exact key _ (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct_def R)

end DCAG.SheafOfModules.DerivedMonoidal

end
