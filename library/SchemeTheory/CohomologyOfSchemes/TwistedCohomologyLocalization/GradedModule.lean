/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/GradedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TwistActionMorphism
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap

/-!
# The graded cohomology of the twists of a module

Let `L` be an invertible module and `F` a module on a scheme `X`.  For an open `U` the sum
`⨁ⱼ Hᵖ(U, F ⊗ Lʲ)` is a graded module over the ring `⨁ₙ Γ(X, Lⁿ)`.

## Main definitions

* `twist`: the module `F ⊗ Lʲ`.
* `twistedCohomologyModule`: the sum `⨁ⱼ Hᵖ(U, F ⊗ Lʲ)`.
* `act`: the multiplication of a class by a section of `Lⁿ`.
* `gmodule`: the graded module.

## Main results

* `of_smul_of`: the multiplication of homogeneous elements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CV, 09MR
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology DCAG.SheafOfModules
open DCAG.SheafOfModules.TwistAction
open scoped DirectSum

universe u

namespace DCAG.Cohomology.TwistedGradedModule

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

/-! ### Homomorphisms and cohomology classes -/

section Functoriality

variable {Y : Type u} [TopologicalSpace Y]
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- The image of a class under a composite is the image of its image. -/
theorem map_comp_apply (p : ℕ) (U : Opens Y) {A B D : SheafOfModules.{u} R}
    (f : A ⟶ B) (g : B ⟶ D) (z : (Hgroup R U p A : Type u)) :
    (Hfunctor R U p).map (f ≫ g) z =
      (Hfunctor R U p).map g ((Hfunctor R U p).map f z) :=
  congr($((Hfunctor R U p).map_comp f g) z)

/-- The identity acts as the identity on cohomology classes. -/
theorem map_id_apply (p : ℕ) (U : Opens Y) (A : SheafOfModules.{u} R)
    (z : (Hgroup R U p A : Type u)) :
    (Hfunctor R U p).map (𝟙 A) z = z :=
  congr($((Hfunctor R U p).map_id A) z)

/-- Equal homomorphisms have equal actions on cohomology classes. -/
private theorem map_congr_apply (p : ℕ) (U : Opens Y) {A B : SheafOfModules.{u} R}
    {f g : A ⟶ B} (h : f = g) (z : (Hgroup R U p A : Type u)) :
    (Hfunctor R U p).map f z = (Hfunctor R U p).map g z := by
  subst h
  rfl

/-- A sum of homomorphisms acts as the sum on cohomology classes. -/
theorem map_add_apply (p : ℕ) (U : Opens Y) (hadd : (Hfunctor R U p).Additive)
    {A B : SheafOfModules.{u} R} (f g : A ⟶ B) (z : (Hgroup R U p A : Type u)) :
    (Hfunctor R U p).map (f + g) z =
      (Hfunctor R U p).map f z + (Hfunctor R U p).map g z :=
  congr($((Hfunctor R U p).map_add (f := f) (g := g)) z)

/-- The zero homomorphism acts as zero on cohomology classes. -/
theorem map_zero_apply (p : ℕ) (U : Opens Y) (hadd : (Hfunctor R U p).Additive)
    {A B : SheafOfModules.{u} R} (z : (Hgroup R U p A : Type u)) :
    (Hfunctor R U p).map (0 : A ⟶ B) z = 0 :=
  congr($((Hfunctor R U p).map_zero A B) z)

end Functoriality

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible (sectionSiteRing X) (sectionSiteSheaf X) L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The functor `Hᵖ(U, -)` is additive. -/
theorem additive_Hfunctor (U : X.Opens) (p : ℕ) :
    (Hfunctor X.ringCatSheaf U p).Additive :=
  Functor.additive_rightDerived (secF X.ringCatSheaf U) p

/-- The module `F ⊗ Lʲ`. -/
abbrev twist (F : X.Modules) (j : ℤ) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨(sectionSiteRing X), Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X))
        (forget₂ CommRingCat RingCat) ((sectionSiteSheaf X))⟩).obj (F)).obj
    ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L j)))

/-- The group `Γ(X, Lⁿ)`. -/
abbrev sectionPiece (n : ℕ) : Type u :=
  (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.obj
    (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))

/-- The group `Hᵖ(U, F ⊗ Lʲ)`. -/
abbrev gradedPiece (F : X.Modules) (p : ℕ) (U : X.Opens) (j : ℤ) : Type u :=
  (Hgroup X.ringCatSheaf U p (twist X L F j) : Type u)

/-- The graded group `⨁ⱼ Hᵖ(U, F ⊗ Lʲ)`. -/
abbrev twistedCohomologyModule (F : X.Modules) (p : ℕ) (U : X.Opens) : Type u :=
  ⨁ j : ℤ, gradedPiece X L F p U j

/-- The isomorphism `F ⊗ Lⁱ ≅ F ⊗ Lʲ` for `i = j`. -/
abbrev reindexTwist (F : X.Modules) {i i' : ℤ} (h : i = i') :
    twist X L F i ⟶ twist X L F i' :=
  (Invertible.tensorProductIso (sectionSiteRing X) (sectionSiteSheaf X) (Iso.refl F)
    (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L h)).hom

/-- The isomorphism for equal degrees does not change a class. -/
theorem map_reindexTwist_heq (F : X.Modules) (p : ℕ) (U : X.Opens) {i i' : ℤ} (h : i = i')
    (ξ : gradedPiece X L F p U i) :
    HEq ((Hfunctor X.ringCatSheaf U p).map (reindexTwist X L F h) ξ) ξ := by
  subst h
  refine heq_of_eq ((map_congr_apply X.ringCatSheaf p U
    (tensorProductIso_reindex_hom_of_eq (sectionSiteRing X) (sectionSiteSheaf X) F L
      (rfl : i = i)) ξ).trans ?_)
  exact map_id_apply X.ringCatSheaf p U (twist X L F i) ξ

/-- The product in `Hᵖ(U, F ⊗ Lⁿ⁺ʲ)` of a section of `Lⁿ` and a class in `Hᵖ(U, F ⊗ Lʲ)`. -/
def act (F : X.Modules) (p : ℕ) (U : X.Opens) (n j : ℤ)
    (s : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L n).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))
    (ξ : gradedPiece X L F p U j) : gradedPiece X L F p U (n + j) :=
  (Hfunctor X.ringCatSheaf U p).map
    (actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F n j s) ξ

/-- The product is additive in the section. -/
theorem act_add (F : X.Modules) (p : ℕ) (U : X.Opens) (n j : ℤ)
    (s s' : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L n).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))
    (ξ : gradedPiece X L F p U j) :
    act X L F p U n j (s + s') ξ = act X L F p U n j s ξ + act X L F p U n j s' ξ := by
  refine (map_congr_apply X.ringCatSheaf p U
    (actionOf_add (sectionSiteRing X) (sectionSiteSheaf X) L F n j s s') ξ).trans ?_
  exact map_add_apply X.ringCatSheaf p U (additive_Hfunctor X U p) _ _ ξ

/-- The product with the zero section is zero. -/
theorem act_zero (F : X.Modules) (p : ℕ) (U : X.Opens) (n j : ℤ)
    (ξ : gradedPiece X L F p U j) :
    act X L F p U n j
      (0 : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L n).val.obj
        (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) ξ = 0 := by
  refine (map_congr_apply X.ringCatSheaf p U
    (actionOf_zero (sectionSiteRing X) (sectionSiteSheaf X) L F n j) ξ).trans ?_
  exact map_zero_apply X.ringCatSheaf p U (additive_Hfunctor X U p) ξ

/-- The unit section acts as the identity, up to `0 + j = j`. -/
theorem act_one_heq (F : X.Modules) (p : ℕ) (U : X.Opens) (j : ℤ) (ξ : gradedPiece X L F p U j) :
    HEq (act X L F p U ((0 : ℕ) : ℤ) j
      (GradedMonoid.GOne.one (A := fun n : ℕ ↦ sectionPiece X L n)) ξ) ξ := by
  refine HEq.trans (heq_of_eq (congrArg (fun z ↦ act X L F p U 0 j z ξ)
    (sectionRingGradedOne_eq (sectionSiteRing X) (sectionSiteSheaf X) L))) ?_
  refine HEq.trans (heq_of_eq (congrArg (fun φ ↦ (Hfunctor X.ringCatSheaf U p).map φ ξ)
    (actionOf_one (sectionSiteRing X) (sectionSiteSheaf X) L F j))) ?_
  exact map_reindexTwist_heq X L F p U (Int.zero_add j).symm ξ

/-- The product `s t` of sections acts as `t` followed by `s`, up to `(n + m) + j = n + (m + j)`. -/
theorem act_mul_heq (F : X.Modules) (p : ℕ) (U : X.Opens) {n m : ℕ} (j : ℤ)
    (s : sectionPiece X L n) (t : sectionPiece X L m) (ξ : gradedPiece X L F p U j) :
    HEq (act X L F p U ((n + m : ℕ) : ℤ) j
        (GradedMonoid.GMul.mul (A := fun n : ℕ ↦ sectionPiece X L n) s t) ξ)
      (act X L F p U (n : ℤ) ((m : ℤ) + j) s (act X L F p U (m : ℤ) j t ξ)) := by
  have hdeg : (n : ℤ) + ((m : ℤ) + j) = ((n + m : ℕ) : ℤ) + j := by push_cast; ring
  refine HEq.trans (heq_of_eq (congrArg (fun z ↦ act X L F p U ((n + m : ℕ) : ℤ) j z ξ)
    ((chosenRingStructure (sectionSiteRing X) (sectionSiteSheaf X) L).mul_eq n m s t))) ?_
  refine HEq.trans (heq_of_eq (congrArg (fun φ ↦ (Hfunctor X.ringCatSheaf U p).map φ ξ)
    (actionOf_sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L F n m j s t hdeg))) ?_
  refine HEq.trans (heq_of_eq ?_) (map_reindexTwist_heq X L F p U hdeg
    (act X L F p U (n : ℤ) ((m : ℤ) + j) s (act X L F p U (m : ℤ) j t ξ)))
  exact (map_comp_apply X.ringCatSheaf p U _ _ ξ).trans
    (map_comp_apply X.ringCatSheaf p U _ _
      ((Hfunctor X.ringCatSheaf U p).map
        (actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) j t) ξ))

/-- The sum `⨁ⱼ Hᵖ(U, F ⊗ Lʲ)` is a graded module over `⨁ₙ Γ(X, Lⁿ)`. -/
@[instance_reducible]
def gmodule (F : X.Modules) (p : ℕ) (U : X.Opens) :
    DirectSum.Gmodule (fun n : ℕ ↦ sectionPiece X L n) (fun j : ℤ ↦ gradedPiece X L F p U j)
      where
  smul {n j} s ξ := act X L F p U (n : ℤ) j s ξ
  one_smul := fun ⟨j, ξ⟩ ↦ Sigma.ext (Int.zero_add j) (act_one_heq X L F p U j ξ)
  mul_smul := fun ⟨n, s⟩ ⟨m, t⟩ ⟨j, ξ⟩ ↦
    Sigma.ext (show ((n + m : ℕ) : ℤ) + j = (n : ℤ) + ((m : ℤ) + j) by push_cast; ring)
      (act_mul_heq X L F p U j s t ξ)
  smul_add _ _ _ := map_add _ _ _
  smul_zero _ := map_zero _
  add_smul s s' ξ := act_add X L F p U _ _ s s' ξ
  zero_smul ξ := act_zero X L F p U _ _ ξ

attribute [local instance] gmodule

/-- The sum `⨁ⱼ Hᵖ(U, F ⊗ Lʲ)` is a module over `⨁ₙ Γ(X, Lⁿ)`. -/
instance instModule (F : X.Modules) (p : ℕ) (U : X.Opens) :
    Module (sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L)
      (twistedCohomologyModule X L F p U) :=
  DirectSum.Gmodule.module _ _

/-- The product of homogeneous elements is the product of a section and a class. -/
theorem of_smul_of (F : X.Modules) (p : ℕ) (U : X.Opens) (n : ℕ) (j : ℤ)
    (s : sectionPiece X L n) (ξ : gradedPiece X L F p U j) :
    (DirectSum.of _ n s : sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) •
        (DirectSum.of _ j ξ : twistedCohomologyModule X L F p U) =
      DirectSum.of _ ((n : ℤ) + j) (act X L F p U (n : ℤ) j s ξ) :=
  DirectSum.Gmodule.of_smul_of _ _ s ξ

end DCAG.Cohomology.TwistedGradedModule
