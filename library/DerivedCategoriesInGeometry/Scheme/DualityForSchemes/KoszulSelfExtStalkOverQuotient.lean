/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtStalkOverQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulIteratedContractionClass
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulQuotientStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtAlgebraDescent
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Preliminaries.CommutativeAlgebra.ExteriorPower.HomBaseChange
public import Preliminaries.MoreOnAlgebra.LinearityOverASurjection
public import Preliminaries.SheavesOfModules.ConormalSheafStalk
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Sheafify

/-!
# The stalks of the self-Ext algebra over the stalk of the quotient

Let `O♯` be a sheaf of commutative rings on a space and `K` a Koszul complex of `φ : (O♯)ʳ ⟶ O♯`
that resolves the quotient `O_X`. At a point `x` with `S = (O_X)_x` the stalk of the degree-`m`
piece of the self-Ext algebra is `Hom_S(⋀ᵐ_S(Sʳ), S)`, linearly over `S`.

## Main definitions

* `DCAG.RegularSequence.KoszulChainData.descendSectionAddEquiv`,
  `DCAG.RegularSequence.KoszulChainData.descendStalkAddEquiv`: the sections and the stalk of a piece
  of the algebra over `O_X` are those of the piece over `O♯`.
* `DCAG.RegularSequence.KoszulChainData.homologyPieceStalkEquiv`: the stalk of a piece as
  `O_x`-linear maps from an exterior power.
* `DCAG.RegularSequence.KoszulChainData.extSelfAlgebraStalkDualEquiv`: the isomorphism over `S`.

## Main results

* `DCAG.RegularSequence.KoszulChainData.descendStalkAddEquiv_smul`: the identification of stalks is
  semilinear.
* `DCAG.RegularSequence.KoszulChainData.descendPieceAddEquiv_homogeneousProd`: it respects products
  of degree-one sections.

## Implementation notes

The identifications between the algebras over `O♯` and over `O_X` are identities of abelian groups.
They are stated as `AddEquiv`, since each of the two scalar actions is an instance on one side only.
They become linear over `S` because `O_x → S` is surjective.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.SheafOfModules.SheafHomStalk DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-! ### The sections and the stalk of a descended piece -/

/-- The sections of a piece of the self-Ext algebra over `O_X` are those of the piece over `O♯`. -/
def descendSectionAddEquiv (n : ℤ) (U : (Opens ↥X)ᵒᵖ) :
    (commVal (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece n)).obj U ≃+
      (commVal (Rc := quotientStructureSheaf Rc φ) ((extSelfAlgebra Rc K).piece n)).obj U :=
  AddEquiv.refl _

/-- The identification of sections takes the action of a section of `O♯` to that of its image in
`O_X`. -/
theorem descendSectionAddEquiv_smul (n : ℤ) (U : (Opens ↥X)ᵒᵖ) (a : Rc.obj.obj U)
    (s : (commVal (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece n)).obj U) :
    descendSectionAddEquiv Rc K n U (a • s) =
      (show (quotientStructureSheaf Rc φ).obj.obj U from
          (toQuotientRingSheaf.{u, u, u} (quotientIdeal Rc φ)).hom.app U a) •
        descendSectionAddEquiv Rc K n U s := by
  have : Sheaf.IsLocallySurjective (quotientRingHom (quotientIdeal Rc φ)) :=
    isLocallySurjective_quotientRingHom_idealOfHom φ
  exact (DCAG.SheafOfModules.ChangeOfRings.liftedSMul_app
    (quotientRingHom (quotientIdeal Rc φ))
    ((homologyGradedAlgebra Rc (cochain Rc K)).piece n)
    (smul_homologyPiece_eq_zero Rc K n) a s).symm

/-- The stalk of a piece of the self-Ext algebra over `O_X` is that of the piece over `O♯`. -/
def descendStalkAddEquiv (n : ℤ) (x : ↥X) :
    modStalk (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece n) x ≃+
      modStalk (Rc := quotientStructureSheaf Rc φ) ((extSelfAlgebra Rc K).piece n) x :=
  AddEquiv.refl _

omit [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The stalk of the quotient map is surjective. -/
theorem surjective_quotientStalkRingHom (x : ↥X) :
    Function.Surjective (quotientStalkRingHom Rc φ x).hom := by
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥X)
      (toQuotientRingSheaf.{u, u, u} (quotientIdeal Rc φ)).hom :=
    DCAG.Sites.isLocallySurjective_toQuotientRingSheaf (quotientIdeal Rc φ)
  exact DCAG.Sites.Conormal.stalkMap_surjective
    (toQuotientRingSheaf.{u, u, u} (quotientIdeal Rc φ)).hom x

omit [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The stalk of the quotient map, as a ring homomorphism to `TopCat.Presheaf.stalk`, for which the
actions on stalks of modules are found. -/
def quotientStalkHom (x : ↥X) :
    ↑(ringStalk Rc x) →+* ↑(quotientStructureStalk Rc φ x) :=
  (quotientStalkRingHom Rc φ x).hom

omit [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The stalk of the quotient map takes the germ of a section to the germ of its image. -/
theorem quotientStalkHom_germ (x : ↥X) (W : Opens ↥X) (hx : x ∈ W) (a : Rc.obj.obj (op W)) :
    quotientStalkHom Rc (φ := φ) x (TopCat.Presheaf.germ Rc.obj W x hx a) =
      TopCat.Presheaf.germ (quotientStructureSheaf Rc φ).obj W x hx
        ((toQuotientRingSheaf.{u, u, u} (quotientIdeal Rc φ)).hom.app (op W) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx
    (toQuotientRingSheaf.{u, u, u} (quotientIdeal Rc φ)).hom a

omit [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The map `quotientStalkHom` is surjective. -/
theorem surjective_quotientStalkHom (x : ↥X) :
    Function.Surjective (quotientStalkHom Rc (φ := φ) x) :=
  surjective_quotientStalkRingHom Rc (φ := φ) x

/-- The identification of stalks takes the germ of a section to the germ of the same section. -/
theorem descendStalkAddEquiv_germAt (n : ℤ) (x : ↥X) (W : Opens ↥X) (hx : x ∈ W)
    (t : (commVal (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece n)).obj (op W)) :
    descendStalkAddEquiv Rc K n x
        (germAt ((homologyGradedAlgebra Rc (cochain Rc K)).piece n) W x hx t) =
      germAt (Rc := quotientStructureSheaf Rc φ) ((extSelfAlgebra Rc K).piece n) W x hx
        (descendSectionAddEquiv Rc K n (op W) t) := rfl

/-- The identification of stalks takes the action of a germ of `O♯` to that of its image in the
stalk of `O_X`. -/
theorem descendStalkAddEquiv_smul (n : ℤ) (x : ↥X) (a : ↑(ringStalk Rc x))
    (m : modStalk (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece n) x) :
    descendStalkAddEquiv Rc K n x (a • m) =
      quotientStalkHom Rc (φ := φ) x a • descendStalkAddEquiv Rc K n x m := by
  obtain ⟨U₁, hU₁, a₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := X) Rc.obj a
  obtain ⟨U₂, hU₂, s, rfl⟩ :=
    exists_germ_eq ((homologyGradedAlgebra Rc (cochain Rc K)).piece n) m
  have hmem : x ∈ U₁ ⊓ U₂ := mem_inf hU₁ hU₂
  rw [← TopCat.Presheaf.germ_res_apply (X := X) Rc.obj
      (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) x hmem a₀,
    ← germAt_resLE ((homologyGradedAlgebra Rc (cochain Rc K)).piece n)
      (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hmem s,
    ← germAt_smul ((homologyGradedAlgebra Rc (cochain Rc K)).piece n) hmem _ _,
    descendStalkAddEquiv_germAt, descendStalkAddEquiv_germAt, descendSectionAddEquiv_smul,
    quotientStalkHom_germ Rc (φ := φ) x (U₁ ⊓ U₂) hmem]
  exact germAt_smul (Rc := quotientStructureSheaf Rc φ) ((extSelfAlgebra Rc K).piece n) hmem _ _

/-! ### The ordered product of degree-one sections survives descent -/

/-- The sections of a piece of the self-Ext algebra over `O_X` are those of the piece over `O♯`, for
the form of the sections in which the graded multiplication is stated. -/
def descendPieceAddEquiv (n : ℤ) (U : (Opens ↥X)ᵒᵖ) :
    ((homologyGradedAlgebra Rc (cochain Rc K)).piece n).val.obj U ≃+
      ((extSelfAlgebra Rc K).piece n).val.obj U :=
  AddEquiv.refl _

/-- The product of degree-one local sections is the same in the self-Ext algebras over `O♯` and over
`O_X`. -/
theorem descendPieceAddEquiv_homogeneousProd (n : ℕ) (U : (Opens ↥X)ᵒᵖ)
    (z : Fin n → ((homologyGradedAlgebra Rc (cochain Rc K)).piece 1).val.obj U) :
    descendPieceAddEquiv Rc K (n : ℤ) U
        ((homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra.homogeneousProd
          U n z) =
      (extSelfAlgebra Rc K).toPresheafGradedAlgebra.homogeneousProd U n
        (fun i ↦ descendPieceAddEquiv Rc K 1 U (z i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [homogeneousProd_succ_right
          (homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra U k,
        homogeneousProd_succ_right (extSelfAlgebra Rc K).toPresheafGradedAlgebra U k,
        ← ih (fun i ↦ z i.castSucc)]
      rfl

/-! ### The stalk of a piece, linearly over the stalk of the quotient -/

/-- The piece `H^n(SheafHom(K, K))` of the self-Ext algebra is the Ext sheaf `Ext^n(O_X, O_X)`. -/
def homologyPieceIsoExt (n : ℤ) :
    (homologyGradedAlgebra Rc (cochain Rc K)).piece n ≅
      derivedSheafExt Rc
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))))
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ)))) n :=
  (derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).symm ≪≫
    derivedSheafExtMapIso Rc n (Iso.refl _)
      (asIso (DerivedCategory.Q.map (cochainAugmentation Rc K)) ≪≫
        DerivedCategory.Q.mapIso (quotientSingleIso Rc (φ := φ)))

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- The isomorphism of a piece of the self-Ext algebra with an internal Hom sheaf factors through
the Ext sheaf. -/
theorem homIso_eq (n : ℤ) :
    homIso Rc K n = homologyPieceIsoExt Rc K n ≪≫ extIsoInternalHom Rc K n :=
  (Iso.trans_assoc _ _ _).symm

/-- The stalk of the degree-`m` piece of the self-Ext algebra is the module of `O_x`-linear maps
from `⋀ᵐ((O_x)ʳ)` to the stalk of the quotient module. -/
def homologyPieceStalkEquiv (m : ℕ) (x : ↥X) :
    modStalk (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ)) x ≃ₗ[
        ringStalk Rc x]
      (⋀[↑(TopCat.Presheaf.stalk Rc.obj x)]^m (Fin r → ↑(TopCat.Presheaf.stalk Rc.obj x)) →ₗ[
        ringStalk Rc x] modStalk (quotient Rc (φ := φ)) x) :=
  modStalkEquivOfIso Rc (homologyPieceIsoExt Rc K ((m : ℕ) : ℤ)) x ≪≫ₗ extStalkEquiv Rc K m x

/-- The stalk of the degree-`m` piece of the self-Ext algebra is the module of `O_x`-linear maps
from `⋀ᵐ((O_x)ʳ)` to the stalk of the sheaf of rings `O_X`. -/
def homologyPieceStalkStructureEquiv (m : ℕ) (x : ↥X) :=
  letI := quotientStalkAlgebra Rc φ x
  (homologyPieceStalkEquiv Rc K m x ≪≫ₗ
    LinearEquiv.arrowCongr (LinearEquiv.refl (ringStalk Rc x) _)
      (cokernelStalkLinearEquivStructureStalk Rc φ x) :
    modStalk (Rc := Rc) ((homologyGradedAlgebra Rc (cochain Rc K)).piece ((m : ℕ) : ℤ)) x ≃ₗ[
        ringStalk Rc x]
      (⋀[↑(TopCat.Presheaf.stalk Rc.obj x)]^m (Fin r → ↑(TopCat.Presheaf.stalk Rc.obj x)) →ₗ[
        ringStalk Rc x] ↑(quotientStructureStalk Rc φ x)))

/-- At a point `x` with `S = (O_X)_x`, the stalk of the degree-`m` piece of the self-Ext algebra
over `O_X` is `Hom_S(⋀ᵐ_S(Sʳ), S)`, linearly over `S`. -/
def extSelfAlgebraStalkDualEquiv (m : ℕ) (x : ↥X) :=
  letI := quotientStalkAlgebra Rc φ x
  (DCAG.Module.LinearEquiv.ofSemilinearAddEquiv (surjective_quotientStalkHom Rc (φ := φ) x)
      (descendStalkAddEquiv Rc K ((m : ℕ) : ℤ) x)
      (descendStalkAddEquiv_smul Rc K ((m : ℕ) : ℤ) x)
      (homologyPieceStalkStructureEquiv Rc K m x) ≪≫ₗ
    exteriorPower.homFreeBaseChangeEquiv ↑(ringStalk Rc x)
      ↑(quotientStructureStalk Rc φ x) (Fin r) m :
    modStalk (Rc := quotientStructureSheaf Rc φ)
        ((extSelfAlgebra Rc K).piece ((m : ℕ) : ℤ)) x ≃ₗ[
        ↑(quotientStructureStalk Rc φ x)]
      Module.Dual ↑(quotientStructureStalk Rc φ x)
        (⋀[↑(quotientStructureStalk Rc φ x)]^m (Fin r → ↑(quotientStructureStalk Rc φ x))))

end DCAG.RegularSequence.KoszulChainData
